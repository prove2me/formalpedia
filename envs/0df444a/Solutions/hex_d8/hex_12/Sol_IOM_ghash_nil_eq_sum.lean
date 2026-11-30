-- Prove2me | solution 1 for IOM.ghash_nil_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T15:25:20.872366+00:00
-- url     : https://prove2.me/submissions/54e4edb2-50a8-4517-9b26-2394558fd1fd

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

namespace GhashRemark

open Polynomial

-- The helpers `polyOf`, `phi` below follow the AES-GCM pilot bridge (aes-gcm-pilot, Ghash.lean).

noncomputable def polyOf (f : ℕ → Bool) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if f i then X ^ i else 0

theorem coeff_polyOf (f : ℕ → Bool) (n j : ℕ) :
    (polyOf f n).coeff j = if j < n ∧ f j then 1 else 0 := by
  simp only [polyOf, finsetSum_coeff]
  have e : ∀ x, (if f x = true then (X ^ x : (ZMod 2)[X]).coeff j else 0) =
      if j = x then (if f j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> simp [h, coeff_X_pow]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_zero, e, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h : j < n <;> simp [h]

noncomputable def phi (v : BitVec 128) : (ZMod 2)[X] := polyOf v.getMsbD 128

theorem coeff_phi (v : BitVec 128) (j : ℕ) : (phi v).coeff j = if v.getMsbD j then 1 else 0 := by
  rw [phi, coeff_polyOf]
  by_cases h : j < 128
  · simp [h]
  · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    simp [h, this]

theorem phi_xor (a b : BitVec 128) : phi (a ^^^ b) = phi a + phi b := by
  ext j; simp only [coeff_phi, coeff_add, BitVec.getMsbD_xor]
  cases a.getMsbD j <;> cases b.getMsbD j <;> decide

theorem natDegree_phi (v : BitVec 128) : (phi v).natDegree ≤ 127 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_phi]
  have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
  simp [this]

theorem phi_inj {a b : BitVec 128} (h : phi a = phi b) : a = b := by
  apply BitVec.eq_of_getMsbD_eq; intro j hj
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_phi] at this
  cases ha : a.getMsbD j <;> cases hb : b.getMsbD j <;> simp_all

theorem toPoly_eq (a : IOM.Block) : IOM.toPoly a = phi a := by
  unfold IOM.toPoly phi polyOf
  rw [← Fin.sum_univ_eq_sum_range (fun i => if a.getMsbD i then (X : (ZMod 2)[X]) ^ i else 0)]

theorem natDegree_gcmPoly : IOM.gcmPoly.natDegree = 128 := by
  unfold IOM.gcmPoly; compute_degree!

theorem monic_gcmPoly : IOM.gcmPoly.Monic := by
  unfold IOM.gcmPoly; monicity!


def T (c : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * T c n + (if c n then 1 else 0)

theorem sum_eq_T (c : ℕ → Bool) (n : ℕ) :
    ∑ i ∈ Finset.range n, (if c i then 2 ^ (n - 1 - i) else 0) = T c n := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [Finset.sum_range_succ, T, ← ih, Finset.mul_sum]
    have : ∀ i ∈ Finset.range n, (if c i then 2 ^ (n + 1 - 1 - i) else 0) =
        2 * (if c i then 2 ^ (n - 1 - i) else 0) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [this]; split_ifs <;> simp [pow_succ, mul_comm]
    rw [Finset.sum_congr rfl this]
    simp

theorem testBit_T (c : ℕ → Bool) : ∀ n j, j < n → (T c n).testBit (n - 1 - j) = c j := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [T]
    by_cases hjn : j = n
    · subst hjn
      simp only [Nat.sub_self, Nat.add_sub_cancel, Nat.zero_sub, Nat.testBit_zero]
      cases c j <;> simp
    · have hj' : j < n := by omega
      have : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [this, Nat.testBit_succ]
      have h2 : (2 * T c n + if c n = true then 1 else 0) / 2 = T c n := by
        split_ifs <;> omega
      rw [h2]; exact ih j hj'

theorem getMsbD_ofPoly (f : (ZMod 2)[X]) (j : ℕ) (hj : j < 128) :
    (IOM.ofPoly f).getMsbD j = decide (f.coeff j = 1) := by
  unfold IOM.ofPoly
  have hs : (∑ i : Fin 128, if f.coeff i = 1 then 2 ^ (127 - (i : ℕ)) else 0) =
      T (fun i => decide (f.coeff i = 1)) 128 := by
    rw [← sum_eq_T, ← Fin.sum_univ_eq_sum_range
      (fun i => if (fun i => decide (f.coeff i = 1)) i = true then 2 ^ (128 - 1 - i) else 0)]
    simp
  rw [hs, BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat]
  have h1 : 128 - 1 - j < 128 := by omega
  have := testBit_T (fun i => decide (f.coeff i = 1)) 128 j hj
  simp only [decide_eq_true h1, decide_eq_true hj, Bool.true_and]
  exact this


theorem phi_ofPoly (f : (ZMod 2)[X]) (hf : f.natDegree ≤ 127) : phi (IOM.ofPoly f) = f := by
  ext j
  rw [coeff_phi]
  by_cases hj : j < 128
  · rw [getMsbD_ofPoly f j hj]
    generalize f.coeff j = z
    have hz : z = 0 ∨ z = 1 := by revert z; decide
    rcases hz with rfl | rfl <;> simp
  · have h1 : (IOM.ofPoly f).getMsbD j = false := by
      simp [BitVec.getMsbD_eq_getLsbD]; omega
    rw [h1, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem natDegree_lt_gmul (a b : IOM.Block) :
    ((IOM.toPoly a * IOM.toPoly b) %ₘ IOM.gcmPoly).natDegree ≤ 127 := by
  have h := natDegree_modByMonic_lt (IOM.toPoly a * IOM.toPoly b) monic_gcmPoly
    (by intro h; have := natDegree_gcmPoly; rw [h] at this; simp at this)
  rw [natDegree_gcmPoly] at h; omega

theorem phi_gmul (a b : IOM.Block) :
    phi (IOM.gmul a b) = (IOM.toPoly a * IOM.toPoly b) %ₘ IOM.gcmPoly := by
  unfold IOM.gmul
  exact phi_ofPoly _ (natDegree_lt_gmul a b)

noncomputable abbrev ι := AdjoinRoot.mk IOM.gcmPoly

noncomputable def ψ (a : IOM.Block) : AdjoinRoot IOM.gcmPoly := ι (phi a)

theorem ψ_xor (a b : IOM.Block) : ψ (a ^^^ b) = ψ a + ψ b := by
  simp [ψ, phi_xor]

theorem ψ_gmul (a b : IOM.Block) : ψ (IOM.gmul a b) = ψ a * ψ b := by
  unfold ψ
  have e : ι (IOM.toPoly a * IOM.toPoly b) = ι (phi a) * ι (phi b) := by
    rw [toPoly_eq, toPoly_eq, map_mul]
  rw [phi_gmul, ← e, AdjoinRoot.mk_eq_mk]
  refine ⟨-((IOM.toPoly a * IOM.toPoly b) /ₘ IOM.gcmPoly), ?_⟩
  have := modByMonic_add_div (IOM.toPoly a * IOM.toPoly b) IOM.gcmPoly
  linear_combination this

theorem phi_gone : phi IOM.gone = 1 := by
  ext j
  rw [coeff_phi, coeff_one]
  by_cases hj : j < 128
  · have : ∀ j < 128, IOM.gone.getMsbD j = (j == 0) := by decide
    rw [this j hj]
    by_cases h : j = 0 <;> simp [h]
  · have h1 : IOM.gone.getMsbD j = false := by
      simp [BitVec.getMsbD_eq_getLsbD]; omega
    rw [h1]; simp; omega

theorem ψ_gone : ψ IOM.gone = 1 := by simp [ψ, phi_gone]

theorem ψ_zero : ψ 0 = 0 := by
  have : phi 0 = 0 := by
    ext j; simp [coeff_phi]
  show ι (phi 0) = 0
  rw [this]; exact map_zero _

set_option maxRecDepth 20000 in
theorem ψ_inj {a b : IOM.Block} (h : ψ a = ψ b) : a = b := by
  apply phi_inj
  unfold ψ at h
  rw [AdjoinRoot.mk_eq_mk] at h
  have h1 : (phi a - phi b).natDegree ≤ max (phi a).natDegree (phi b).natDegree :=
    natDegree_sub_le _ _
  have h2 := natDegree_phi a
  have h3 := natDegree_phi b
  have hlt : (phi a - phi b).natDegree < IOM.gcmPoly.natDegree := by
    rw [natDegree_gcmPoly]; omega
  have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h hlt
  exact sub_eq_zero.mp h0


theorem ψ_foldl_xor (l : List IOM.Block) : ∀ z, ψ (l.foldl (· ^^^ ·) z) = ψ z + (l.map ψ).sum := by
  induction l with
  | nil => intro z; simp
  | cons a l ih => intro z; simp [ih, ψ_xor, add_assoc]

theorem ψ_gpow (L : IOM.Block) (k : ℕ) : ψ (IOM.gpow L k) = ψ L ^ k := by
  unfold IOM.gpow
  induction k with
  | zero => simp [ψ_gone]
  | succ k ih => rw [Function.iterate_succ_apply', ψ_gmul, ih, pow_succ, mul_comm]

theorem ψ_fold (L : IOM.Block) (cs : List IOM.Bits) :
    ∀ (Y : IOM.Block) (n : ℕ),
    ψ (cs.foldl (fun Y Xj => IOM.gmul L (Y ^^^ IOM.Block.ofBits Xj)) Y) =
      ψ L ^ cs.length * ψ Y +
        ((cs.zipIdx n).map fun p => ψ (IOM.Block.ofBits p.1) * ψ L ^ (n + cs.length - p.2)).sum := by
  induction cs with
  | nil => intro Y n; simp
  | cons c cs ih =>
    intro Y n
    rw [List.foldl_cons, ih, ψ_gmul, ψ_xor, List.zipIdx_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have : ∀ p ∈ cs.zipIdx (n + 1),
        ψ (IOM.Block.ofBits p.1) * ψ L ^ (n + 1 + cs.length - p.2) =
          ψ (IOM.Block.ofBits p.1) * ψ L ^ (n + (cs.length + 1) - p.2) := by
      intro p _; congr 2; omega
    rw [List.map_congr_left this]
    simp only [Nat.add_sub_cancel_left]
    ring

theorem str_append (n : ℕ) (hn : n < 2 ^ 64) : IOM.str 64 0 ++ IOM.str 64 n = IOM.str 128 n := by
  apply List.ext_getElem
  · simp [IOM.str]
  · intro k h1 h2
    simp only [IOM.str, List.length_append, List.length_ofFn] at h1 h2
    simp only [IOM.str, List.getElem_append, List.getElem_ofFn, List.length_ofFn]
    split_ifs with hk
    · simp only [Nat.zero_testBit]
      symm
      apply Nat.testBit_lt_two_pow
      calc n < 2 ^ 64 := hn
        _ ≤ 2 ^ (128 - 1 - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · congr 1; omega

end GhashRemark

open GhashRemark in
theorem solution (L : IOM.Block) (N : IOM.Bits) (hN : IOM.ValidNonce N) (h96 : N.length ≠ 96) :
    let X := (N ++ IOM.zeros (128 * IOM.blockLen 128 N - N.length) ++ IOM.str 128 N.length).toChunks 128
    IOM.ghash L [] N =
      (X.zipIdx.map fun p => IOM.gmul (IOM.Block.ofBits p.1) (IOM.gpow L (X.length - p.2))).foldl (· ^^^ ·) 0 := by
  intro X
  have hlen : N.length < 2 ^ 64 := by have := hN.2; omega
  have hb : IOM.blockLen 128 ([] : IOM.Bits) = 0 := by simp [IOM.blockLen]
  have hg : IOM.ghash L [] N = (X.foldl (fun Y Xj => IOM.gmul L (Y ^^^ IOM.Block.ofBits Xj)) 0) := by
    unfold IOM.ghash
    simp only [hb, List.length_nil, IOM.zeros, List.replicate_zero, List.nil_append, mul_zero,
      Nat.sub_zero]
    simp only [X, IOM.zeros]
    rw [List.append_assoc (N ++ _), str_append _ hlen]
  apply ψ_inj
  rw [hg, ψ_fold L X 0 0, ψ_foldl_xor, ψ_zero, List.map_map]
  simp only [ψ_zero, mul_zero, zero_add, Function.comp_def, ψ_gmul, ψ_gpow]
