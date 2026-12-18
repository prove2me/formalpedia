-- Prove2me | solution 1 for PRUMicrocrypt.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:59:04.285405+00:00
-- url     : https://prove2.me/submissions/7db775c6-8871-4fc9-b20a-752a64b76bee

import Mathlib
import Definitions.hex_b3.hex_83.Def_PRUMicrocrypt_recorderHat

set_option autoImplicit false

open Matrix

namespace L31Aux
open PRUMicrocrypt

variable {n : ℕ}

/-- a record with prescribed relations -/
def mkRec (L R : Multiset (Edge n)) (h : Multiset.card L + Multiset.card R ≤ 2 ^ n) : Record n :=
  ⟨⟨(⟨Multiset.card L, by omega⟩, ⟨Multiset.card R, by omega⟩), (⟨L, rfl⟩, ⟨R, rfl⟩)⟩, h⟩

@[simp] lemma mkRec_L (L R : Multiset (Edge n)) (h) : (mkRec L R h).L = L := rfl
@[simp] lemma mkRec_R (L R : Multiset (Edge n)) (h) : (mkRec L R h).R = R := rfl

lemma rec_ext {r r' : Record n} (hL : r.L = r'.L) (hR : r.R = r'.R) : r = r' := by
  obtain ⟨⟨⟨a, b⟩, ⟨s1, s2⟩⟩, h⟩ := r
  obtain ⟨⟨⟨a', b'⟩, ⟨s1', s2'⟩⟩, h'⟩ := r'
  simp only [Record.L, Record.R] at hL hR
  obtain ⟨s1, hs1⟩ := s1
  obtain ⟨s2, hs2⟩ := s2
  obtain ⟨s1', hs1'⟩ := s1'
  obtain ⟨s2', hs2'⟩ := s2'
  simp only at hL hR
  subst hL hR
  have ha : a = a' := Fin.ext (hs1.symm.trans hs1')
  have hb : b = b' := Fin.ext (hs2.symm.trans hs2')
  subst ha hb
  rfl

lemma size_le (r : Record n) : r.size ≤ 2 ^ n := by
  obtain ⟨⟨⟨a, b⟩, ⟨s1, s2⟩⟩, h⟩ := r
  have e1 : Multiset.card (s1 : Multiset (Edge n)) = a := s1.2
  have e2 : Multiset.card (s2 : Multiset (Edge n)) = b := s2.2
  show Multiset.card (s1 : Multiset (Edge n)) + Multiset.card (s2 : Multiset (Edge n)) ≤ 2 ^ n
  rw [e1, e2]; exact h

/-- the set of values of `π` on the edges of a record -/
def fset (π : Edge n → Idx n) (r : Record n) : Finset (Idx n) := ((r.L + r.R).map π).toFinset

lemma fset_card_le (π : Edge n → Idx n) (r : Record n) : (fset π r).card ≤ r.size := by
  unfold fset Record.size
  calc ((r.L + r.R).map π).toFinset.card ≤ Multiset.card ((r.L + r.R).map π) :=
        Multiset.toFinset_card_le _
    _ = Multiset.card r.L + Multiset.card r.R := by simp

/-- the generic recorder: add the edge `mk q.1 p.1` to `L` (`side = false`) or to `R` (`side = true`) -/
noncomputable def Gop (side : Bool) (mk : Idx n → Idx n → Edge n) (π : Edge n → Idx n) :
    Matrix (QLR n) (QLR n) ℂ := fun p q =>
  if q.2.size ≤ 2 ^ n - 1 ∧ p.1 ∉ fset π q.2 ∧
      (if side then p.2.L = q.2.L ∧ p.2.R = mk q.1 p.1 ::ₘ q.2.R
        else p.2.L = mk q.1 p.1 ::ₘ q.2.L ∧ p.2.R = q.2.R)
  then invSqrtGap n (fset π q.2).card else 0

/-- the support condition -/
def Gcond (side : Bool) (mk : Idx n → Idx n → Edge n) (π : Edge n → Idx n) (p q : QLR n) : Prop :=
  q.2.size ≤ 2 ^ n - 1 ∧ p.1 ∉ fset π q.2 ∧
      (if side then p.2.L = q.2.L ∧ p.2.R = mk q.1 p.1 ::ₘ q.2.R
        else p.2.L = mk q.1 p.1 ::ₘ q.2.L ∧ p.2.R = q.2.R)

instance (side : Bool) (mk : Idx n → Idx n → Edge n) (π : Edge n → Idx n) (p q : QLR n) :
    Decidable (Gcond side mk π p q) := by unfold Gcond; infer_instance

lemma Gop_apply (side : Bool) (mk : Idx n → Idx n → Edge n) (π : Edge n → Idx n) (p q : QLR n) :
    Gop side mk π p q = if Gcond side mk π p q then invSqrtGap n (fset π q.2).card else 0 := by
  unfold Gop Gcond; rfl

/-- structural hypotheses on the edge maker -/
structure Good (mk : Idx n → Idx n → Edge n) (π : Edge n → Idx n) : Prop where
  proj : ∀ a b, π (mk a b) = b
  inj : ∀ a a' b, mk a b = mk a' b → a = a'

lemma Gcond_unique {side : Bool} {mk : Idx n → Idx n → Edge n} {π : Edge n → Idx n}
    (hg : Good mk π) {p q q' : QLR n} (h : Gcond side mk π p q) (h' : Gcond side mk π p q') :
    q = q' := by
  obtain ⟨-, hn, hs⟩ := h
  obtain ⟨-, hn', hs'⟩ := h'
  have key : ∀ (M M' S S' : Multiset (Edge n)) (a a' : Idx n),
      mk a p.1 ::ₘ M = mk a' p.1 ::ₘ M' → p.1 ∉ ((M + S).map π).toFinset →
      a = a' ∧ M = M' := by
    intro M M' S S' a a' he hnot
    by_cases haa : a = a'
    · subst haa; exact ⟨rfl, (Multiset.cons_inj_right _).mp he⟩
    · exfalso
      have hm : mk a' p.1 ∈ mk a p.1 ::ₘ M := by rw [he]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp hm with h1 | h1
      · exact haa (hg.inj _ _ _ h1).symm
      · apply hnot
        rw [Multiset.mem_toFinset, Multiset.mem_map]
        exact ⟨mk a' p.1, Multiset.mem_add.mpr (Or.inl h1), hg.proj _ _⟩
  cases side
  · simp only [Bool.false_eq_true, if_false] at hs hs'
    obtain ⟨hL, hR⟩ := hs
    obtain ⟨hL', hR'⟩ := hs'
    obtain ⟨h1, h2⟩ := key q.2.L q'.2.L q.2.R q'.2.R q.1 q'.1 (hL.symm.trans hL') hn
    exact Prod.ext h1 (rec_ext h2 (hR.symm.trans hR'))
  · simp only [if_true] at hs hs'
    obtain ⟨hL, hR⟩ := hs
    obtain ⟨hL', hR'⟩ := hs'
    have hn2 : p.1 ∉ ((q.2.R + q.2.L).map π).toFinset := by
      unfold fset at hn; rwa [add_comm] at hn
    obtain ⟨h1, h2⟩ := key q.2.R q'.2.R q.2.L q'.2.L q.1 q'.1 (hR.symm.trans hR') hn2
    exact Prod.ext h1 (rec_ext (hL.symm.trans hL') h2)


lemma Gcond_count {side : Bool} {mk : Idx n → Idx n → Edge n} {π : Edge n → Idx n}
    (q : QLR n) (hq : q.2.size ≤ 2 ^ n - 1) :
    (Finset.univ.filter (fun p => Gcond side mk π p q)).card = 2 ^ n - (fset π q.2).card := by
  have hcount : (Finset.univ.filter (fun y : Idx n => y ∉ fset π q.2)).card =
      2 ^ n - (fset π q.2).card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp [Finset.filter_mem_eq_inter]
  rw [← hcount]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.2.1
  · intro p hp p' hp' he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    obtain ⟨-, -, hs⟩ := hp
    obtain ⟨-, -, hs'⟩ := hp'
    cases side
    · simp only [Bool.false_eq_true, if_false] at hs hs'
      exact Prod.ext he (rec_ext (by rw [hs.1, hs'.1, he]) (by rw [hs.2, hs'.2]))
    · simp only [if_true] at hs hs'
      exact Prod.ext he (rec_ext (by rw [hs.1, hs'.1]) (by rw [hs.2, hs'.2, he]))
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hb : q.2.size + 1 ≤ 2 ^ n := by omega
    cases side
    · refine ⟨(y, mkRec (mk q.1 y ::ₘ q.2.L) q.2.R (by
          simp only [Multiset.card_cons]; unfold Record.size at hb; omega)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Gcond, Bool.false_eq_true,
        if_false, mkRec_L, mkRec_R, and_self, and_true]
      exact ⟨hq, hy⟩
    · refine ⟨(y, mkRec q.2.L (mk q.1 y ::ₘ q.2.R) (by
          simp only [Multiset.card_cons]; unfold Record.size at hb; omega)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Gcond, if_true,
        mkRec_L, mkRec_R, and_self, and_true]
      exact ⟨hq, hy⟩

lemma invSqrtGap_sq (c : ℕ) (hc : c < 2 ^ n) :
    star (invSqrtGap n c) * invSqrtGap n c = (((2 ^ n - c : ℕ) : ℝ)⁻¹ : ℂ) := by
  unfold invSqrtGap
  have hpos : (0 : ℝ) < (2:ℝ) ^ n - c := by
    have : (c : ℝ) < (2:ℝ) ^ n := by exact_mod_cast hc
    linarith
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  push_cast [hc.le]
  ring

lemma Gop_gram {side : Bool} {mk : Idx n → Idx n → Edge n} {π : Edge n → Idx n}
    (hg : Good mk π) :
    (Gop side mk π)ᴴ * Gop side mk π =
      Matrix.diagonal (fun q : QLR n => if q.2.size ≤ 2 ^ n - 1 then (1 : ℂ) else 0) := by
  ext q' q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Gop_apply]
  by_cases hqq : q' = q
  · subst hqq
    simp only [if_true]
    have h1 : ∀ p : QLR n, star (if Gcond side mk π p q' then invSqrtGap n (fset π q'.2).card
        else 0) * (if Gcond side mk π p q' then invSqrtGap n (fset π q'.2).card else 0) =
        if Gcond side mk π p q' then star (invSqrtGap n (fset π q'.2).card) *
          invSqrtGap n (fset π q'.2).card else 0 := by
      intro p; split_ifs <;> simp
    simp only [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    by_cases hs : q'.2.size ≤ 2 ^ n - 1
    · rw [if_pos hs, Gcond_count q' hs]
      have hc : (fset π q'.2).card < 2 ^ n := by
        have := fset_card_le π q'.2
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
      rw [invSqrtGap_sq _ hc]
      have hne : (2 ^ n - (fset π q'.2).card : ℕ) ≠ 0 := by omega
      push_cast
      exact mul_inv_cancel₀ (by exact_mod_cast hne)
    · rw [if_neg hs]
      have : (Finset.univ.filter (fun p => Gcond side mk π p q')) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun h => hs h.1
      rw [this]; simp
  · rw [if_neg hqq]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    by_cases h1 : Gcond side mk π p q'
    · by_cases h2 : Gcond side mk π p q
      · exact absurd (Gcond_unique hg h1 h2) hqq
      · simp [h2]
    · simp [h1]

end L31Aux

namespace L31Alg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma pi_conj {A : Matrix ι ι ℂ} (h : A * Aᴴ * A = A) : Aᴴ * A * Aᴴ = Aᴴ := by
  have := congrArg Matrix.conjTranspose h
  simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using this

lemma pi_conj' {A : Matrix ι ι ℂ} (h : A * Aᴴ * A = A) : Aᴴ * (Aᴴ)ᴴ * Aᴴ = Aᴴ := by
  rw [Matrix.conjTranspose_conjTranspose]; exact pi_conj h

lemma pi_add {A B : Matrix ι ι ℂ} (hA : A * Aᴴ * A = A) (hB : B * Bᴴ * B = B)
    (h1 : Aᴴ * B = 0) (h2 : A * Bᴴ = 0) : (A + B) * (A + B)ᴴ * (A + B) = A + B := by
  have h3 : Bᴴ * A = 0 := by
    have := congrArg Matrix.conjTranspose h1
    simpa [Matrix.conjTranspose_mul] using this
  have h4 : B * Aᴴ = 0 := by
    have := congrArg Matrix.conjTranspose h2
    simpa [Matrix.conjTranspose_mul] using this
  rw [Matrix.conjTranspose_add]
  simp only [Matrix.add_mul, Matrix.mul_add]
  have e1 : A * Aᴴ * B = 0 := by rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
  have e2 : A * Bᴴ * A = 0 := by rw [h2, Matrix.zero_mul]
  have e3 : A * Bᴴ * B = 0 := by rw [h2, Matrix.zero_mul]
  have e4 : B * Aᴴ * A = 0 := by rw [h4, Matrix.zero_mul]
  have e5 : B * Aᴴ * B = 0 := by rw [h4, Matrix.zero_mul]
  have e6 : B * Bᴴ * A = 0 := by rw [Matrix.mul_assoc, h3, Matrix.mul_zero]
  rw [hA, hB, e1, e2, e3, e4, e5, e6]
  abel

lemma pi_mul_proj {V Q : Matrix ι ι ℂ} (hV : V * Vᴴ * V = V) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hc : Vᴴ * V * Q = Q * (Vᴴ * V)) : (V * Q) * (V * Q)ᴴ * (V * Q) = V * Q := by
  rw [Matrix.conjTranspose_mul, hQh]
  calc V * Q * (Q * Vᴴ) * (V * Q) = V * (Q * Q) * (Vᴴ * V * Q) := by
        simp only [Matrix.mul_assoc]
    _ = V * Q * (Q * (Vᴴ * V)) := by rw [hQQ, hc]
    _ = V * (Q * Q) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = V * (Vᴴ * V * Q) := by rw [hQQ, Matrix.mul_assoc, hc]
    _ = V * Q := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV]

lemma pi_proj_mul {V Q : Matrix ι ι ℂ} (hV : V * Vᴴ * V = V) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hc : V * Vᴴ * Q = Q * (V * Vᴴ)) : (Q * V) * (Q * V)ᴴ * (Q * V) = Q * V := by
  rw [Matrix.conjTranspose_mul, hQh]
  calc Q * V * (Vᴴ * Q) * (Q * V) = Q * (V * Vᴴ * (Q * Q)) * V := by
        simp only [Matrix.mul_assoc]
    _ = Q * (Q * (V * Vᴴ)) * V := by rw [hQQ, hc]
    _ = (Q * Q) * (V * Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = Q * V := by rw [hQQ, hV]

lemma proj_sub {P : Matrix ι ι ℂ} (hP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]; abel

lemma herm_sub {P : Matrix ι ι ℂ} (hP : Pᴴ = P) : (1 - P)ᴴ = 1 - P := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]

/-- `Vᴴ V` of a partial isometry relation gives `V Vᴴ` idempotent -/
lemma range_proj {V : Matrix ι ι ℂ} (hV : V * Vᴴ * V = V) : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
  rw [← Matrix.mul_assoc, hV]

lemma range_herm (V : Matrix ι ι ℂ) : (V * Vᴴ)ᴴ = V * Vᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- partial isometries are contractions -/
lemma contraction_of_pi {Z : Matrix ι ι ℂ} (hZ : Z * Zᴴ * Z = Z) (v : ι → ℂ) :
    ∑ i, Complex.normSq ((Z *ᵥ v) i) ≤ ∑ i, Complex.normSq (v i) := by
  have hnorm : ∀ w : ι → ℂ, ∑ i, Complex.normSq (w i) = (star w ⬝ᵥ w).re := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.normSq_apply]; simp [Complex.mul_re]
  set P := Zᴴ * Z with hPdef
  have hPh : Pᴴ = P := by rw [hPdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP : P * P = P := by rw [hPdef, ← Matrix.mul_assoc, pi_conj hZ]
  have hZv : star (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = star v ⬝ᵥ (P *ᵥ v) := by
    calc star (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = (star v ᵥ* Zᴴ) ⬝ᵥ (Z *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = ((star v ᵥ* Zᴴ) ᵥ* Z) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = (star v ᵥ* (Zᴴ * Z)) ⬝ᵥ v := by rw [Matrix.vecMul_vecMul]
      _ = star v ⬝ᵥ (P *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
  have hQ : star v ⬝ᵥ ((1 - P) *ᵥ v) = star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) := by
    symm
    calc star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = (star v ᵥ* (1 - P)ᴴ) ⬝ᵥ ((1 - P) *ᵥ v) := by
          rw [Matrix.star_mulVec]
      _ = ((star v ᵥ* (1 - P)ᴴ) ᵥ* (1 - P)) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = (star v ᵥ* ((1 - P)ᴴ * (1 - P))) ⬝ᵥ v := by rw [Matrix.vecMul_vecMul]
      _ = (star v ᵥ* (1 - P)) ⬝ᵥ v := by rw [herm_sub hPh, proj_sub hPP]
      _ = star v ⬝ᵥ ((1 - P) *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
  have hsplit : star v ⬝ᵥ v = star v ⬝ᵥ (P *ᵥ v) + star v ⬝ᵥ ((1 - P) *ᵥ v) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  rw [hnorm, hnorm, hZv]
  have h0 : 0 ≤ (star v ⬝ᵥ ((1 - P) *ᵥ v)).re := by
    rw [hQ, ← hnorm]; exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  rw [hsplit, Complex.add_re]
  linarith

end L31Alg

namespace L31Alg

section recorder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (V1 V2 P1 P2 D : Matrix ι ι ℂ)

/-- the hypotheses of the abstract recorder algebra -/
structure Hyp : Prop where
  hV1 : V1ᴴ * V1 = D
  hV2 : V2ᴴ * V2 = D
  hV1D : V1 * D = V1
  hV2D : V2 * D = V2
  hDh : Dᴴ = D
  hc1 : D * (V1 * V1ᴴ) = V1 * V1ᴴ * D
  hc2 : D * (V2 * V2ᴴ) = V2 * V2ᴴ * D
  hP1V2 : P1 * V2 = 0
  hP2V1 : P2 * V1 = 0
  hP1D : P1 * D = P1
  hDP1 : D * P1 = P1
  hP2D : P2 * D = P2
  hDP2 : D * P2 = P2
  hP1h : P1ᴴ = P1
  hP2h : P2ᴴ = P2
  hP1i : P1 * P1 = P1
  hP2i : P2 * P2 = P2

variable {V1 V2 P1 P2 D}

lemma Hyp.piV1 (h : Hyp V1 V2 P1 P2 D) : V1 * V1ᴴ * V1 = V1 := by
  rw [Matrix.mul_assoc, h.hV1, h.hV1D]

lemma Hyp.piV2 (h : Hyp V1 V2 P1 P2 D) : V2 * V2ᴴ * V2 = V2 := by
  rw [Matrix.mul_assoc, h.hV2, h.hV2D]

lemma Hyp.piVrec (h : Hyp V1 V2 P1 P2 D) :
    let V := V1 * (1 - V2 * V2ᴴ) + (1 - V1 * V1ᴴ) * V2ᴴ
    V * Vᴴ * V = V := by
  intro V
  have hQh : (1 - V2 * V2ᴴ)ᴴ = 1 - V2 * V2ᴴ := herm_sub (range_herm V2)
  have hQQ : (1 - V2 * V2ᴴ) * (1 - V2 * V2ᴴ) = 1 - V2 * V2ᴴ := proj_sub (range_proj h.piV2)
  have hQ'h : (1 - V1 * V1ᴴ)ᴴ = 1 - V1 * V1ᴴ := herm_sub (range_herm V1)
  have hQ'Q' : (1 - V1 * V1ᴴ) * (1 - V1 * V1ᴴ) = 1 - V1 * V1ᴴ := proj_sub (range_proj h.piV1)
  have hA : (V1 * (1 - V2 * V2ᴴ)) * (V1 * (1 - V2 * V2ᴴ))ᴴ * (V1 * (1 - V2 * V2ᴴ)) =
      V1 * (1 - V2 * V2ᴴ) := by
    apply pi_mul_proj h.piV1 hQh hQQ
    rw [h.hV1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, h.hc2]
  have hB : ((1 - V1 * V1ᴴ) * V2ᴴ) * ((1 - V1 * V1ᴴ) * V2ᴴ)ᴴ * ((1 - V1 * V1ᴴ) * V2ᴴ) =
      (1 - V1 * V1ᴴ) * V2ᴴ := by
    apply pi_proj_mul (pi_conj' h.piV2) hQ'h hQ'Q'
    rw [Matrix.conjTranspose_conjTranspose, h.hV2, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, h.hc1]
  apply pi_add hA hB
  · -- Aᴴ B = 0
    rw [Matrix.conjTranspose_mul, hQh]
    have : V1ᴴ * ((1 - V1 * V1ᴴ) * V2ᴴ) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, pi_conj h.piV1,
        sub_self, Matrix.zero_mul]
    rw [Matrix.mul_assoc, this, Matrix.mul_zero]
  · -- A Bᴴ = 0
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ'h]
    have : (1 - V2 * V2ᴴ) * (V2 * (1 - V1 * V1ᴴ)) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h.piV2, sub_self, Matrix.zero_mul]
    rw [Matrix.mul_assoc, this, Matrix.mul_zero]

lemma Hyp.piW1 (h : Hyp V1 V2 P1 P2 D) : (V1 * P1) * (V1 * P1)ᴴ * (V1 * P1) = V1 * P1 :=
  pi_mul_proj h.piV1 h.hP1h h.hP1i (by rw [h.hV1, h.hDP1, h.hP1D])

lemma Hyp.piW2 (h : Hyp V1 V2 P1 P2 D) : (V2 * P2) * (V2 * P2)ᴴ * (V2 * P2) = V2 * P2 :=
  pi_mul_proj h.piV2 h.hP2h h.hP2i (by rw [h.hV2, h.hDP2, h.hP2D])

lemma Hyp.W2W1 (h : Hyp V1 V2 P1 P2 D) : (V2 * P2) * (V1 * P1) = 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P2, h.hP2V1, Matrix.zero_mul, Matrix.mul_zero]

lemma Hyp.W1W2 (h : Hyp V1 V2 P1 P2 D) : (V1 * P1) * (V2 * P2) = 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P1, h.hP1V2, Matrix.zero_mul, Matrix.mul_zero]

lemma Hyp.piWrec (h : Hyp V1 V2 P1 P2 D) :
    let W := V1 * P1 + (V2 * P2)ᴴ
    W * Wᴴ * W = W := by
  intro W
  apply pi_add h.piW1 (pi_conj' h.piW2)
  · rw [← Matrix.conjTranspose_mul, h.W2W1, Matrix.conjTranspose_zero]
  · rw [Matrix.conjTranspose_conjTranspose, h.W1W2]



/-- right-associated rewriting rules -/
lemma Hyp.rules (h : Hyp V1 V2 P1 P2 D) :
    (∀ X : Matrix ι ι ℂ, V1ᴴ * (V1 * X) = D * X) ∧ (∀ X : Matrix ι ι ℂ, V2ᴴ * (V2 * X) = D * X) ∧
    (∀ X : Matrix ι ι ℂ, P1 * (V2 * X) = 0) ∧ (∀ X : Matrix ι ι ℂ, P2 * (V1 * X) = 0) ∧
    (∀ X : Matrix ι ι ℂ, P1 * (D * X) = P1 * X) ∧ (∀ X : Matrix ι ι ℂ, P2 * (D * X) = P2 * X) ∧
    (∀ X : Matrix ι ι ℂ, D * (P1 * X) = P1 * X) ∧ (∀ X : Matrix ι ι ℂ, D * (P2 * X) = P2 * X) ∧
    (∀ X : Matrix ι ι ℂ, P1 * (P1 * X) = P1 * X) ∧ (∀ X : Matrix ι ι ℂ, P2 * (P2 * X) = P2 * X) ∧
    (∀ X : Matrix ι ι ℂ, V1ᴴ * (P2 * X) = 0) ∧ (∀ X : Matrix ι ι ℂ, V2ᴴ * (P1 * X) = 0) ∧
    (∀ X : Matrix ι ι ℂ, V1 * (V1ᴴ * (V1 * X)) = V1 * X) ∧
    (∀ X : Matrix ι ι ℂ, V2 * (V2ᴴ * (V2 * X)) = V2 * X) ∧
    (∀ X : Matrix ι ι ℂ, V1ᴴ * (V1 * (V1ᴴ * X)) = V1ᴴ * X) ∧
    (∀ X : Matrix ι ι ℂ, V2ᴴ * (V2 * (V2ᴴ * X)) = V2ᴴ * X) ∧
    V1ᴴ * P2 = 0 ∧ V2ᴴ * P1 = 0 ∧ P1 * V2 = 0 ∧ P2 * V1 = 0 ∧ P1 * D = P1 ∧ P2 * D = P2 ∧
    V1ᴴ * V1 = D ∧ V2ᴴ * V2 = D ∧ P1 * P1 = P1 ∧ P2 * P2 = P2 := by
  have e1 : V1ᴴ * P2 = 0 := by
    have := congrArg Matrix.conjTranspose h.hP2V1
    rwa [Matrix.conjTranspose_mul, h.hP2h, Matrix.conjTranspose_zero] at this
  have e2 : V2ᴴ * P1 = 0 := by
    have := congrArg Matrix.conjTranspose h.hP1V2
    rwa [Matrix.conjTranspose_mul, h.hP1h, Matrix.conjTranspose_zero] at this
  refine ⟨fun X => by rw [← Matrix.mul_assoc, h.hV1], fun X => by rw [← Matrix.mul_assoc, h.hV2],
    fun X => by rw [← Matrix.mul_assoc, h.hP1V2, Matrix.zero_mul],
    fun X => by rw [← Matrix.mul_assoc, h.hP2V1, Matrix.zero_mul],
    fun X => by rw [← Matrix.mul_assoc, h.hP1D], fun X => by rw [← Matrix.mul_assoc, h.hP2D],
    fun X => by rw [← Matrix.mul_assoc, h.hDP1], fun X => by rw [← Matrix.mul_assoc, h.hDP2],
    fun X => by rw [← Matrix.mul_assoc, h.hP1i], fun X => by rw [← Matrix.mul_assoc, h.hP2i],
    fun X => by rw [← Matrix.mul_assoc, e1, Matrix.zero_mul],
    fun X => by rw [← Matrix.mul_assoc, e2, Matrix.zero_mul],
    fun X => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.piV1],
    fun X => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.piV2],
    fun X => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pi_conj h.piV1],
    fun X => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pi_conj h.piV2],
    e1, e2, h.hP1V2, h.hP2V1, h.hP1D, h.hP2D, h.hV1, h.hV2, h.hP1i, h.hP2i⟩

lemma Hyp.WhV (h : Hyp V1 V2 P1 P2 D) :
    (V1 * P1 + (V2 * P2)ᴴ)ᴴ * (V1 * (1 - V2 * V2ᴴ) + (1 - V1 * V1ᴴ) * V2ᴴ) =
      P1 + V2 * (P2 * V2ᴴ) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h.rules
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    h.hP1h, h.hP2h, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
    r11, r12, r13, r14, r15, r16, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero, zero_sub, add_zero, zero_add, sub_self, neg_zero]
  abel

lemma Hyp.WhW (h : Hyp V1 V2 P1 P2 D) :
    (V1 * P1 + (V2 * P2)ᴴ)ᴴ * (V1 * P1 + (V2 * P2)ᴴ) = P1 + V2 * (P2 * V2ᴴ) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h.rules
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    h.hP1h, h.hP2h, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
    r11, r12, r13, r14, r15, r16, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero, zero_sub, add_zero, zero_add, sub_self, neg_zero]

lemma Hyp.WVh (h : Hyp V1 V2 P1 P2 D) :
    (V1 * P1 + (V2 * P2)ᴴ) * (V1 * (1 - V2 * V2ᴴ) + (1 - V1 * V1ᴴ) * V2ᴴ)ᴴ =
      V1 * (P1 * V1ᴴ) + P2 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h.rules
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    h.hP1h, h.hP2h, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
    r11, r12, r13, r14, r15, r16, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero, zero_sub, add_zero, zero_add, sub_self, neg_zero]
  abel

lemma Hyp.WWh (h : Hyp V1 V2 P1 P2 D) :
    (V1 * P1 + (V2 * P2)ᴴ) * (V1 * P1 + (V2 * P2)ᴴ)ᴴ = V1 * (P1 * V1ᴴ) + P2 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h.rules
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    h.hP1h, h.hP2h, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
    r11, r12, r13, r14, r15, r16, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero, zero_sub, add_zero, zero_add, sub_self, neg_zero]

end recorder

end L31Alg

namespace L31Aux
open PRUMicrocrypt

variable {n : ℕ}

/-! ### grading by total record size -/

def IsDeg (A : Matrix (QLR n) (QLR n) ℂ) (δ : ℤ) : Prop :=
  ∀ p q, A p q ≠ 0 → (p.2.size : ℤ) = q.2.size + δ

lemma IsDeg.mul {A B : Matrix (QLR n) (QLR n) ℂ} {δ ε : ℤ} (hA : IsDeg A δ) (hB : IsDeg B ε) :
    IsDeg (A * B) (δ + ε) := by
  intro p q h
  rw [Matrix.mul_apply] at h
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hA p r (left_ne_zero_of_mul hr)
  have h2 := hB r q (right_ne_zero_of_mul hr)
  omega

lemma IsDeg.add {A B : Matrix (QLR n) (QLR n) ℂ} {δ : ℤ} (hA : IsDeg A δ) (hB : IsDeg B δ) :
    IsDeg (A + B) δ := by
  intro p q h
  rw [Matrix.add_apply] at h
  by_cases ha : A p q = 0
  · rw [ha, zero_add] at h; exact hB p q h
  · exact hA p q ha

lemma IsDeg.sub {A B : Matrix (QLR n) (QLR n) ℂ} {δ : ℤ} (hA : IsDeg A δ) (hB : IsDeg B δ) :
    IsDeg (A - B) δ := by
  intro p q h
  rw [Matrix.sub_apply] at h
  by_cases ha : A p q = 0
  · rw [ha, zero_sub, neg_ne_zero] at h; exact hB p q h
  · exact hA p q ha

lemma IsDeg.conj {A : Matrix (QLR n) (QLR n) ℂ} {δ : ℤ} (hA : IsDeg A δ) : IsDeg Aᴴ (-δ) := by
  intro p q h
  rw [Matrix.conjTranspose_apply, star_ne_zero] at h
  have := hA q p h
  omega

lemma isDeg_diagonal (f : QLR n → ℂ) : IsDeg (Matrix.diagonal f) 0 := by
  intro p q h
  rw [Matrix.diagonal_apply] at h
  split_ifs at h with hpq
  · subst hpq; simp
  · exact absurd rfl h

lemma isDeg_one : IsDeg (1 : Matrix (QLR n) (QLR n) ℂ) 0 := by
  rw [← Matrix.diagonal_one]; exact isDeg_diagonal _

lemma IsDeg.comm_sz {A : Matrix (QLR n) (QLR n) ℂ} (hA : IsDeg A 0) (f : ℕ → ℂ) :
    Matrix.diagonal (fun q : QLR n => f q.2.size) * A = A * Matrix.diagonal (fun q => f q.2.size) := by
  ext p q
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : A p q = 0
  · simp [h]
  · have := hA p q h
    have hs : p.2.size = q.2.size := by omega
    rw [hs, mul_comm]

lemma incr_of_deg {A : Matrix (QLR n) (QLR n) ℂ} {δ : ℤ} (hA : IsDeg A δ) (hδ : δ ≤ 1) :
    IncreasesSizeAtMostOne A := by
  intro p q h
  have := hA p q h
  omega

lemma incr_add {A B : Matrix (QLR n) (QLR n) ℂ} (hA : IncreasesSizeAtMostOne A)
    (hB : IncreasesSizeAtMostOne B) : IncreasesSizeAtMostOne (A + B) := by
  intro p q h
  rw [Matrix.add_apply] at h
  by_cases ha : A p q = 0
  · rw [ha, zero_add] at h; exact hB p q h
  · exact hA p q ha

lemma Gop_deg (side : Bool) (mk : Idx n → Idx n → Edge n) (π : Edge n → Idx n) :
    IsDeg (Gop side mk π) 1 := by
  intro p q h
  rw [Gop_apply] at h
  split_ifs at h with hc
  · obtain ⟨-, -, hs⟩ := hc
    unfold Record.size
    cases side
    · simp only [Bool.false_eq_true, if_false] at hs
      rw [hs.1, hs.2, Multiset.card_cons]; push_cast; ring
    · simp only [if_true] at hs
      rw [hs.1, hs.2, Multiset.card_cons]; push_cast; ring
  · exact absurd rfl h

end L31Aux

namespace L31Aux
open PRUMicrocrypt

variable {n : ℕ}

def mkL : Idx n → Idx n → Edge n := fun a b => (a, b)
def mkR : Idx n → Idx n → Edge n := fun a b => (b, a)

lemma goodL : Good (mkL (n := n)) Prod.snd :=
  ⟨fun _ _ => rfl, fun a a' b h => by simp only [mkL, Prod.mk.injEq] at h; exact h.1⟩
lemma goodR : Good (mkR (n := n)) Prod.fst :=
  ⟨fun _ _ => rfl, fun a a' b h => by simp only [mkR, Prod.mk.injEq] at h; exact h.2⟩

lemma VL_eq : VL n = Gop false mkL Prod.snd := by
  ext p q; simp only [VL, Gop, fset, Record.im, mkL, Bool.false_eq_true, if_false]
  exact if_congr Iff.rfl rfl rfl
lemma VR_eq : VR n = Gop true mkR Prod.fst := by
  ext p q; simp only [VR, Gop, fset, Record.dom, mkR, if_true]
  exact if_congr Iff.rfl rfl rfl
lemma VLbar_eq : VLbar n = Gop true mkL Prod.snd := by
  ext p q; simp only [VLbar, Gop, fset, Record.im, mkL, if_true]
  exact if_congr Iff.rfl rfl rfl
lemma VRbar_eq : VRbar n = Gop false mkR Prod.fst := by
  ext p q; simp only [VRbar, Gop, fset, Record.dom, mkR, Bool.false_eq_true, if_false]
  exact if_congr Iff.rfl rfl rfl

noncomputable def Dsz : Matrix (QLR n) (QLR n) ℂ :=
  Matrix.diagonal (fun q : QLR n => if q.2.size ≤ 2 ^ n - 1 then (1 : ℂ) else 0)

noncomputable def PiL : QLR n → ℂ :=
  fun q => if q.2.IsBijective ∧ q.2.size < 2 ^ n ∧ q.1 ∉ q.2.dom then 1 else 0
noncomputable def PiR : QLR n → ℂ :=
  fun q => if q.2.IsBijective ∧ q.2.size < 2 ^ n ∧ q.1 ∉ q.2.im then 1 else 0

lemma bij_im (r : Record n) (h : r.IsBijective) : r.im.card = r.size := by
  unfold Record.im Record.size
  rw [Multiset.toFinset_card_of_nodup h.2]; simp

lemma bij_dom (r : Record n) (h : r.IsBijective) : r.dom.card = r.size := by
  unfold Record.dom Record.size
  rw [Multiset.toFinset_card_of_nodup h.1]; simp

lemma lt_iff_le_pred (s : ℕ) : s < 2 ^ n ↔ s ≤ 2 ^ n - 1 := by
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

lemma WL_eq : WL n = VL n * Matrix.diagonal PiL := by
  ext p q
  rw [Matrix.mul_diagonal]
  simp only [WL, VL, PiL]
  by_cases hb : q.2.IsBijective ∧ q.2.size < 2 ^ n ∧ q.1 ∉ q.2.dom
  · rw [if_pos hb, mul_one, bij_im _ hb.1]
    have hs : q.2.size ≤ 2 ^ n - 1 := (lt_iff_le_pred _).mp hb.2.1
    by_cases hc : p.1 ∉ q.2.im ∧ p.2.L = (q.1, p.1) ::ₘ q.2.L ∧ p.2.R = q.2.R
    · rw [if_pos ⟨hb.1, hb.2.1, hb.2.2, hc⟩, if_pos ⟨hs, hc⟩]
    · rw [if_neg (fun h => hc ⟨h.2.2.2.1, h.2.2.2.2⟩), if_neg (fun h => hc h.2)]
  · rw [if_neg hb, mul_zero, if_neg (fun h => hb ⟨h.1, h.2.1, h.2.2.1⟩)]

lemma WR_eq : WR n = VR n * Matrix.diagonal PiR := by
  ext p q
  rw [Matrix.mul_diagonal]
  simp only [WR, VR, PiR]
  by_cases hb : q.2.IsBijective ∧ q.2.size < 2 ^ n ∧ q.1 ∉ q.2.im
  · rw [if_pos hb, mul_one, bij_dom _ hb.1]
    have hs : q.2.size ≤ 2 ^ n - 1 := (lt_iff_le_pred _).mp hb.2.1
    by_cases hc : p.1 ∉ q.2.dom ∧ p.2.L = q.2.L ∧ p.2.R = (p.1, q.1) ::ₘ q.2.R
    · rw [if_pos ⟨hb.1, hb.2.1, hb.2.2, hc⟩, if_pos ⟨hs, hc⟩]
    · rw [if_neg (fun h => hc ⟨h.2.2.2.1, h.2.2.2.2⟩), if_neg (fun h => hc h.2)]
  · rw [if_neg hb, mul_zero, if_neg (fun h => hb ⟨h.1, h.2.1, h.2.2.1⟩)]

lemma WLbar_eq : WLbar n = VLbar n * Matrix.diagonal PiL := by
  ext p q
  rw [Matrix.mul_diagonal]
  simp only [WLbar, VLbar, PiL]
  by_cases hb : q.2.IsBijective ∧ q.2.size < 2 ^ n ∧ q.1 ∉ q.2.dom
  · rw [if_pos hb, mul_one, bij_im _ hb.1]
    have hs : q.2.size ≤ 2 ^ n - 1 := (lt_iff_le_pred _).mp hb.2.1
    by_cases hc : p.1 ∉ q.2.im ∧ p.2.L = q.2.L ∧ p.2.R = (q.1, p.1) ::ₘ q.2.R
    · rw [if_pos ⟨hb.1, hb.2.1, hb.2.2, hc⟩, if_pos ⟨hs, hc⟩]
    · rw [if_neg (fun h => hc ⟨h.2.2.2.1, h.2.2.2.2⟩), if_neg (fun h => hc h.2)]
  · rw [if_neg hb, mul_zero, if_neg (fun h => hb ⟨h.1, h.2.1, h.2.2.1⟩)]

lemma WRbar_eq : WRbar n = VRbar n * Matrix.diagonal PiR := by
  ext p q
  rw [Matrix.mul_diagonal]
  simp only [WRbar, VRbar, PiR]
  by_cases hb : q.2.IsBijective ∧ q.2.size < 2 ^ n ∧ q.1 ∉ q.2.im
  · rw [if_pos hb, mul_one, bij_dom _ hb.1]
    have hs : q.2.size ≤ 2 ^ n - 1 := (lt_iff_le_pred _).mp hb.2.1
    by_cases hc : p.1 ∉ q.2.dom ∧ p.2.L = (p.1, q.1) ::ₘ q.2.L ∧ p.2.R = q.2.R
    · rw [if_pos ⟨hb.1, hb.2.1, hb.2.2, hc⟩, if_pos ⟨hs, hc⟩]
    · rw [if_neg (fun h => hc ⟨h.2.2.2.1, h.2.2.2.2⟩), if_neg (fun h => hc h.2)]
  · rw [if_neg hb, mul_zero, if_neg (fun h => hb ⟨h.1, h.2.1, h.2.2.1⟩)]

end L31Aux

namespace L31Aux
open PRUMicrocrypt

variable {n : ℕ}

lemma IsDeg.cast {A : Matrix (QLR n) (QLR n) ℂ} {δ δ' : ℤ} (h : IsDeg A δ) (e : δ = δ') :
    IsDeg A δ' := e ▸ h

lemma mem_dom_of {r : Record n} {e : Edge n} (h : e ∈ r.L ∨ e ∈ r.R) : e.1 ∈ r.dom := by
  unfold Record.dom
  rw [Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨e, Multiset.mem_add.mpr h, rfl⟩

lemma mem_im_of {r : Record n} {e : Edge n} (h : e ∈ r.L ∨ e ∈ r.R) : e.2 ∈ r.im := by
  unfold Record.im
  rw [Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨e, Multiset.mem_add.mpr h, rfl⟩

lemma new_edge_mem {side : Bool} {mk : Idx n → Idx n → Edge n} {π : Edge n → Idx n}
    {p q : QLR n} (h : Gcond side mk π p q) : mk q.1 p.1 ∈ p.2.L ∨ mk q.1 p.1 ∈ p.2.R := by
  obtain ⟨-, -, hs⟩ := h
  cases side
  · simp only [Bool.false_eq_true, if_false] at hs
    left; rw [hs.1]; exact Multiset.mem_cons_self _ _
  · simp only [if_true] at hs
    right; rw [hs.2]; exact Multiset.mem_cons_self _ _

lemma Gop_mul_Dsz (side : Bool) (mk : Idx n → Idx n → Edge n) (π : Edge n → Idx n) :
    Gop side mk π * Dsz = Gop side mk π := by
  ext p q
  rw [Dsz, Matrix.mul_diagonal, Gop_apply]
  split_ifs with h1 h2
  · rw [mul_one]
  · exact absurd h1.1 h2
  · rw [zero_mul]
  · rw [zero_mul]

lemma Dsz_herm : (Dsz : Matrix (QLR n) (QLR n) ℂ)ᴴ = Dsz := by
  rw [Dsz, Matrix.diagonal_conjTranspose]
  congr 1; funext q; simp only [Pi.star_apply]; split_ifs <;> simp

lemma PiL_GopR (side : Bool) : Matrix.diagonal (PiL (n := n)) * Gop side mkR Prod.fst = 0 := by
  ext p q
  rw [Matrix.diagonal_mul, Gop_apply, Matrix.zero_apply]
  split_ifs with h
  · have hm := mem_dom_of (new_edge_mem h)
    simp only [mkR] at hm
    simp [PiL, hm]
  · rw [mul_zero]

lemma PiR_GopL (side : Bool) : Matrix.diagonal (PiR (n := n)) * Gop side mkL Prod.snd = 0 := by
  ext p q
  rw [Matrix.diagonal_mul, Gop_apply, Matrix.zero_apply]
  split_ifs with h
  · have hm := mem_im_of (new_edge_mem h)
    simp only [mkL] at hm
    simp [PiR, hm]
  · rw [mul_zero]

lemma diag_Dsz (f : QLR n → ℂ) (hf : ∀ q, f q ≠ 0 → q.2.size < 2 ^ n) :
    Matrix.diagonal f * Dsz = Matrix.diagonal f ∧ Dsz * Matrix.diagonal f = Matrix.diagonal f := by
  constructor
  · rw [Dsz, Matrix.diagonal_mul_diagonal]
    congr 1; funext q
    by_cases h : f q = 0
    · rw [h, zero_mul]
    · rw [if_pos ((lt_iff_le_pred _).mp (hf q h)), mul_one]
  · rw [Dsz, Matrix.diagonal_mul_diagonal]
    congr 1; funext q
    by_cases h : f q = 0
    · rw [h, mul_zero]
    · rw [if_pos ((lt_iff_le_pred _).mp (hf q h)), one_mul]

lemma diag01_herm (c : QLR n → Prop) [DecidablePred c] :
    (Matrix.diagonal (fun q : QLR n => if c q then (1 : ℂ) else 0))ᴴ =
      Matrix.diagonal (fun q => if c q then (1 : ℂ) else 0) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext q; simp only [Pi.star_apply]; split_ifs <;> simp

lemma diag01_idem (c : QLR n → Prop) [DecidablePred c] :
    Matrix.diagonal (fun q : QLR n => if c q then (1 : ℂ) else 0) *
      Matrix.diagonal (fun q => if c q then (1 : ℂ) else 0) =
      Matrix.diagonal (fun q => if c q then (1 : ℂ) else 0) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext q; split_ifs <;> simp

lemma hyp_gen (s1 s2 : Bool) :
    L31Alg.Hyp (Gop s1 (mkL (n := n)) Prod.snd) (Gop s2 mkR Prod.fst) (Matrix.diagonal PiL)
      (Matrix.diagonal PiR) Dsz := by
  have hPL : ∀ q : QLR n, PiL q ≠ 0 → q.2.size < 2 ^ n := by
    intro q h; unfold PiL at h; split_ifs at h with hh
    · exact hh.2.1
    · exact absurd rfl h
  have hPR : ∀ q : QLR n, PiR q ≠ 0 → q.2.size < 2 ^ n := by
    intro q h; unfold PiR at h; split_ifs at h with hh
    · exact hh.2.1
    · exact absurd rfl h
  have hdeg1 : IsDeg (Gop s1 (mkL (n := n)) Prod.snd * (Gop s1 mkL Prod.snd)ᴴ) 0 :=
    ((Gop_deg _ _ _).mul (Gop_deg _ _ _).conj).cast (by norm_num)
  have hdeg2 : IsDeg (Gop s2 (mkR (n := n)) Prod.fst * (Gop s2 mkR Prod.fst)ᴴ) 0 :=
    ((Gop_deg _ _ _).mul (Gop_deg _ _ _).conj).cast (by norm_num)
  exact
  { hV1 := Gop_gram goodL
    hV2 := Gop_gram goodR
    hV1D := Gop_mul_Dsz _ _ _
    hV2D := Gop_mul_Dsz _ _ _
    hDh := Dsz_herm
    hc1 := hdeg1.comm_sz (fun s => if s ≤ 2 ^ n - 1 then (1 : ℂ) else 0)
    hc2 := hdeg2.comm_sz (fun s => if s ≤ 2 ^ n - 1 then (1 : ℂ) else 0)
    hP1V2 := PiL_GopR s2
    hP2V1 := PiR_GopL s1
    hP1D := (diag_Dsz _ hPL).1
    hDP1 := (diag_Dsz _ hPL).2
    hP2D := (diag_Dsz _ hPR).1
    hDP2 := (diag_Dsz _ hPR).2
    hP1h := by unfold PiL; exact diag01_herm _
    hP2h := by unfold PiR; exact diag01_herm _
    hP1i := by unfold PiL; exact diag01_idem _
    hP2i := by unfold PiR; exact diag01_idem _ }

end L31Aux

namespace L31Aux
open PRUMicrocrypt

variable {n : ℕ}

lemma incr_V (side : Bool) (mk : Idx n → Idx n → Edge n) (π : Edge n → Idx n) :
    IncreasesSizeAtMostOne (Gop side mk π) ∧ IncreasesSizeAtMostOne (Gop side mk π)ᴴ :=
  ⟨incr_of_deg (Gop_deg _ _ _) le_rfl, incr_of_deg (Gop_deg _ _ _).conj (by norm_num)⟩

lemma incr_Vrec (V1 V2 : Matrix (QLR n) (QLR n) ℂ) (h1 : IsDeg V1 1) (h2 : IsDeg V2 1) :
    IncreasesSizeAtMostOne (V1 * (1 - V2 * V2ᴴ) + (1 - V1 * V1ᴴ) * V2ᴴ) ∧
      IncreasesSizeAtMostOne (V1 * (1 - V2 * V2ᴴ) + (1 - V1 * V1ᴴ) * V2ᴴ)ᴴ := by
  have hA : IsDeg (V1 * (1 - V2 * V2ᴴ)) 1 :=
    (h1.mul (isDeg_one.sub (h2.mul h2.conj))).cast (by norm_num)
  have hB : IsDeg ((1 - V1 * V1ᴴ) * V2ᴴ) (-1) :=
    ((isDeg_one.sub (h1.mul h1.conj)).mul h2.conj).cast (by norm_num)
  refine ⟨incr_add (incr_of_deg hA le_rfl) (incr_of_deg hB (by norm_num)), ?_⟩
  rw [Matrix.conjTranspose_add]
  exact incr_add (incr_of_deg hA.conj (by norm_num)) (incr_of_deg hB.conj (by norm_num))

lemma incr_Wrec (W1 W2 : Matrix (QLR n) (QLR n) ℂ) (h1 : IsDeg W1 1) (h2 : IsDeg W2 1) :
    IncreasesSizeAtMostOne (W1 + W2ᴴ) ∧ IncreasesSizeAtMostOne (W1 + W2ᴴ)ᴴ := by
  refine ⟨incr_add (incr_of_deg h1 le_rfl) (incr_of_deg h2.conj (by norm_num)), ?_⟩
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  exact incr_add (incr_of_deg h1.conj (by norm_num)) (incr_of_deg h2 le_rfl)

lemma degW (side : Bool) (mk : Idx n → Idx n → Edge n) (π : Edge n → Idx n) (f : QLR n → ℂ) :
    IsDeg (Gop side mk π * Matrix.diagonal f) 1 :=
  ((Gop_deg _ _ _).mul (isDeg_diagonal f)).cast (by norm_num)

lemma comm_diag (f g : QLR n → ℂ) :
    Commute (Matrix.diagonal f) (Matrix.diagonal g) := by
  show Matrix.diagonal f * Matrix.diagonal g = Matrix.diagonal g * Matrix.diagonal f
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext q; ring

lemma comm_size (A : Matrix (QLR n) (QLR n) ℂ) (hA : IsDeg A 0) (s : ℕ) :
    Commute A (sizeProj n s) := by
  show A * sizeProj n s = sizeProj n s * A
  exact (hA.comm_sz (fun t => if t = s then (1 : ℂ) else 0)).symm

/-- the commutation statement for `W`-type operators -/
lemma comm_W (s1 s2 : Bool) (s : ℕ) :
    let V1 := Gop s1 (mkL (n := n)) Prod.snd
    let V2 := Gop s2 (mkR (n := n)) Prod.fst
    let W := V1 * Matrix.diagonal PiL + (V2 * Matrix.diagonal PiR)ᴴ
    Commute (Wᴴ * W) (sizeProj n s) ∧ Commute (W * Wᴴ) (sizeProj n s) := by
  intro V1 V2 W
  have h := hyp_gen (n := n) s1 s2
  constructor
  · show Commute ((V1 * Matrix.diagonal PiL + (V2 * Matrix.diagonal PiR)ᴴ)ᴴ *
      (V1 * Matrix.diagonal PiL + (V2 * Matrix.diagonal PiR)ᴴ)) (sizeProj n s)
    rw [h.WhW]
    apply Commute.add_left (comm_diag _ _)
    apply comm_size
    exact ((Gop_deg _ _ _).mul ((isDeg_diagonal _).mul (Gop_deg _ _ _).conj)).cast (by norm_num)
  · show Commute ((V1 * Matrix.diagonal PiL + (V2 * Matrix.diagonal PiR)ᴴ) *
      (V1 * Matrix.diagonal PiL + (V2 * Matrix.diagonal PiR)ᴴ)ᴴ) (sizeProj n s)
    rw [h.WWh]
    apply Commute.add_left _ (comm_diag _ _)
    apply comm_size
    exact ((Gop_deg _ _ _).mul ((isDeg_diagonal _).mul (Gop_deg _ _ _).conj)).cast (by norm_num)

end L31Aux

open PRUMicrocrypt L31Aux L31Alg in
theorem solution (n : ℕ) :
    (∀ Z ∈ [VL n, VR n, Vrec n, Wrec n, VLbar n, VRbar n, Vbar n, Wbar n],
      IsPartialIsometry Z ∧ IncreasesSizeAtMostOne Z ∧ IncreasesSizeAtMostOne Zᴴ) ∧
    ((Wrec n)ᴴ * Vrec n = (Wrec n)ᴴ * Wrec n ∧ Wrec n * (Vrec n)ᴴ = Wrec n * (Wrec n)ᴴ) ∧
    ((Wbar n)ᴴ * Vbar n = (Wbar n)ᴴ * Wbar n ∧ Wbar n * (Vbar n)ᴴ = Wbar n * (Wbar n)ᴴ) ∧
    (∀ s : ℕ, Commute ((Wrec n)ᴴ * Wrec n) (sizeProj n s) ∧
      Commute (Wrec n * (Wrec n)ᴴ) (sizeProj n s) ∧
      Commute ((Wbar n)ᴴ * Wbar n) (sizeProj n s) ∧
      Commute (Wbar n * (Wbar n)ᴴ) (sizeProj n s)) ∧
    (∀ Z ∈ [Vrec n, Wrec n, Vbar n, Wbar n], IsContraction Z ∧ IsContraction Zᴴ) := by
  have hU := hyp_gen (n := n) false true
  have hB := hyp_gen (n := n) true false
  have eVrec : Vrec n = Gop false mkL Prod.snd * (1 - Gop true mkR Prod.fst * (Gop true mkR Prod.fst)ᴴ) +
      (1 - Gop false mkL Prod.snd * (Gop false mkL Prod.snd)ᴴ) * (Gop true mkR Prod.fst)ᴴ := by
    rw [Vrec, VL_eq, VR_eq]
  have eWrec : Wrec n = Gop false mkL Prod.snd * Matrix.diagonal PiL +
      (Gop true mkR Prod.fst * Matrix.diagonal PiR)ᴴ := by
    rw [Wrec, WL_eq, WR_eq, VL_eq, VR_eq]
  have eVbar : Vbar n = Gop true mkL Prod.snd * (1 - Gop false mkR Prod.fst * (Gop false mkR Prod.fst)ᴴ) +
      (1 - Gop true mkL Prod.snd * (Gop true mkL Prod.snd)ᴴ) * (Gop false mkR Prod.fst)ᴴ := by
    rw [Vbar, VLbar_eq, VRbar_eq]
  have eWbar : Wbar n = Gop true mkL Prod.snd * Matrix.diagonal PiL +
      (Gop false mkR Prod.fst * Matrix.diagonal PiR)ᴴ := by
    rw [Wbar, WLbar_eq, WRbar_eq, VLbar_eq, VRbar_eq]
  have piVrec : IsPartialIsometry (Vrec n) := by
    unfold IsPartialIsometry; rw [eVrec]; exact hU.piVrec
  have piWrec : IsPartialIsometry (Wrec n) := by
    unfold IsPartialIsometry; rw [eWrec]; exact hU.piWrec
  have piVbar : IsPartialIsometry (Vbar n) := by
    unfold IsPartialIsometry; rw [eVbar]; exact hB.piVrec
  have piWbar : IsPartialIsometry (Wbar n) := by
    unfold IsPartialIsometry; rw [eWbar]; exact hB.piWrec
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
    rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · unfold IsPartialIsometry; rw [VL_eq]; exact hU.piV1
      · rw [VL_eq]; exact incr_V _ _ _
    · refine ⟨?_, ?_⟩
      · unfold IsPartialIsometry; rw [VR_eq]; exact hU.piV2
      · rw [VR_eq]; exact incr_V _ _ _
    · exact ⟨piVrec, by rw [eVrec]; exact incr_Vrec _ _ (Gop_deg _ _ _) (Gop_deg _ _ _)⟩
    · exact ⟨piWrec, by rw [eWrec]; exact incr_Wrec _ _ (degW _ _ _ _) (degW _ _ _ _)⟩
    · refine ⟨?_, ?_⟩
      · unfold IsPartialIsometry; rw [VLbar_eq]; exact hB.piV1
      · rw [VLbar_eq]; exact incr_V _ _ _
    · refine ⟨?_, ?_⟩
      · unfold IsPartialIsometry; rw [VRbar_eq]; exact hB.piV2
      · rw [VRbar_eq]; exact incr_V _ _ _
    · exact ⟨piVbar, by rw [eVbar]; exact incr_Vrec _ _ (Gop_deg _ _ _) (Gop_deg _ _ _)⟩
    · exact ⟨piWbar, by rw [eWbar]; exact incr_Wrec _ _ (degW _ _ _ _) (degW _ _ _ _)⟩
  · rw [eVrec, eWrec]
    exact ⟨hU.WhV.trans hU.WhW.symm, hU.WVh.trans hU.WWh.symm⟩
  · rw [eVbar, eWbar]
    exact ⟨hB.WhV.trans hB.WhW.symm, hB.WVh.trans hB.WWh.symm⟩
  · intro s
    rw [eWrec, eWbar]
    exact ⟨(comm_W false true s).1, (comm_W false true s).2, (comm_W true false s).1,
      (comm_W true false s).2⟩
  · intro Z hZ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
    have key : ∀ Z : Matrix (QLR n) (QLR n) ℂ, IsPartialIsometry Z →
        IsContraction Z ∧ IsContraction Zᴴ := fun Z hZ =>
      ⟨fun v => contraction_of_pi hZ v, fun v => contraction_of_pi (pi_conj' hZ) v⟩
    rcases hZ with rfl | rfl | rfl | rfl
    · exact key _ piVrec
    · exact key _ piWrec
    · exact key _ piVbar
    · exact key _ piWbar
