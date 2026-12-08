-- Prove2me | solution 1 for StabExtentRank.corollary_6_4
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-08T06:36:27.428526+00:00
-- url     : https://prove2.me/submissions/f6b0caec-ba92-4dc5-a7f1-01a5f97a09c5

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Complete verified proof of `StabExtentRank.corollary_6_4` (c4140492-e9b1-5481-bd40-39cd89e548bd):
-- Magic-state tensor powers χ_δ(ϕ^{⊗n}) = Ω_{ϕ,δ}(n² / log n) and χ_δ(|T⟩^{⊗n}) = Ω_δ(n² / log n)
-- (Sinha & Lovitz, arXiv:2610.06819v1, Corollary 6.4, p. 21).

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank


-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Formalizes `StabExtentRank.lemma_2_4` (10d073a7-6fb1-547a-9882-6d08cef45954).



private lemma zmod2_1_ne_0 : (1 : ZMod 2) ≠ 0 := by decide
private lemma zmod2_0_ne_1 : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_1_add_1 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma zmod2_val_0 : ZMod.val (0 : ZMod 2) = 0 := rfl
private lemma zmod2_val_1 : ZMod.val (1 : ZMod 2) = 1 := rfl

private lemma zmod2_eq_0_or_1 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩; match v, hv with | 0, _ => left; rfl | 1, _ => right; rfl

private def toBits {n : ℕ} (f : Fin n → ZMod 2) : Bits n := fun i => decide (f i = 1)

private lemma bit_decide_eq (a : ZMod 2) : bit (decide (a = 1)) = a := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;> simp [bit, zmod2_0_ne_1]

private lemma decide_bit_eq (b : Bool) : decide (bit b = 1) = b := by
  cases b <;> simp [bit, zmod2_0_ne_1]

private lemma I_pow_mod_four (k : ℕ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma prod_ite_neg_one {α : Type*} [Fintype α] (p : α → Bool) :
    (∏ i : α, if p i then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (Finset.univ.filter fun i => p i).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma prod_ite_eq_zero {n : ℕ} (y z : Bits n) (f : Fin n → ℂ) :
    (∏ i : Fin n, if y i = z i then f i else 0) = if y = z then ∏ i : Fin n, f i else 0 := by
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ i : Fin n, y i ≠ z i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma sigma1_factor (a b : ZMod 2) (y x : Bool) :
    sigma1 a b y x =
      Complex.I ^ (a.val * b.val) *
        (if y = xor (decide (a = 1)) x then (if decide (b = 1) && x then (-1 : ℂ) else 1) else 0) := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  cases y <;> cases x <;>
    simp [sigma1, bit, zmod2_val_0, zmod2_val_1, zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1]

private lemma pauliW_eq_smul_pauliMatrix {n : ℕ} (p : PBar n) :
    ∃ c : Fin 4, pauliW p = Complex.I ^ c.val • pauliMatrix (toBits p.1) (toBits p.2) := by
  let k := (∑ i : Fin n, (p.1 i).val * (p.2 i).val) % 4
  refine ⟨⟨k, Nat.mod_lt _ (by omega)⟩, ?_⟩
  ext y x
  simp only [pauliW, pauliMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  simp_rw [sigma1_factor]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, I_pow_mod_four]
  congr 1
  change (∏ i : Fin n, if y i = xor (toBits p.1 i) (x i) then (if toBits p.2 i && x i then (-1 : ℂ) else 1) else 0) = _
  rw [prod_ite_eq_zero y (fun i => xor (toBits p.1 i) (x i))]
  by_cases h : y = fun i => xor (toBits p.1 i) (x i)
  · rw [if_pos h, if_pos h]; exact prod_ite_neg_one (fun i => toBits p.2 i && x i)
  · rw [if_neg h, if_neg h]

private lemma pauliW_mem_pauliGroupSet {n : ℕ} (p : PBar n) :
    pauliW p ∈ pauliGroupSet n := by
  obtain ⟨c, hc⟩ := pauliW_eq_smul_pauliMatrix p
  exact ⟨c, toBits p.1, toBits p.2, hc⟩

private lemma pauliGroupSet_eq_pauliGroup (n : ℕ) : pauliGroupSet n = pauliGroup n := by
  ext P
  constructor
  · rintro ⟨c, a, b, rfl⟩
    let p : PBar n := (bitVec a, bitVec b)
    obtain ⟨d, hd⟩ := pauliW_eq_smul_pauliMatrix p
    have ha : toBits p.1 = a := funext fun i => decide_bit_eq (a i)
    have hb : toBits p.2 = b := funext fun i => decide_bit_eq (b i)
    rw [ha, hb] at hd
    let e : Fin 4 := ⟨(c.val + (4 - d.val)) % 4, Nat.mod_lt _ (by omega)⟩
    refine ⟨e, p, ?_⟩
    rw [hd, smul_smul, ← pow_add, I_pow_mod_four (e.val + d.val)]
    congr 1
    have hmod : (e.val + d.val) % 4 = c.val % 4 := by
      change ((c.val + (4 - d.val)) % 4 + d.val) % 4 = c.val % 4
      omega
    rw [hmod, ← I_pow_mod_four]
  · rintro ⟨c, p, rfl⟩
    obtain ⟨d, hd⟩ := pauliW_eq_smul_pauliMatrix p
    refine ⟨⟨(c.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩, toBits p.1, toBits p.2, ?_⟩
    rw [hd, smul_smul, ← pow_add, I_pow_mod_four]

private lemma sigma1_conj (a b : ZMod 2) (y x : Bool) :
    conj (sigma1 a b x y) = sigma1 a b y x := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  cases y <;> cases x <;>
    simp [sigma1, bit, zmod2_val_0, zmod2_val_1, zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1]

private lemma pauliW_conjTranspose {n : ℕ} (p : PBar n) : (pauliW p)ᴴ = pauliW p := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Complex.star_def, pauliW, Matrix.of_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ => sigma1_conj (p.1 i) (p.2 i) (y i) (x i)

private lemma pauliW_ne_zero {n : ℕ} (p : PBar n) : pauliW p ≠ 0 := by
  intro h
  have h0 : pauliW p (toBits p.1) (fun _ => false) = 0 := by rw [h]; rfl
  simp only [pauliW, Matrix.of_apply, toBits] at h0
  have hnz : (∏ i : Fin n, sigma1 (p.1 i) (p.2 i) (decide (p.1 i = 1)) false) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [sigma1_factor]
    simp [Complex.I_ne_zero]
  exact hnz h0

private lemma isCliffordUnitary_one (n : ℕ) : IsCliffordUnitary (1 : Op n) := by
  refine ⟨OneMemClass.one_mem _, fun P hP => ?_⟩
  simpa using hP

private lemma isCliffordUnitary_mul {n : ℕ} {U V : Op n}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    IsCliffordUnitary (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun P hP => ?_⟩
  have h1 : U * V * P * star (U * V) = U * (V * P * star V) * star U := by
    simp [star_mul, Matrix.mul_assoc]
  rw [h1]
  exact hU.2 _ (hV.2 P hP)

private lemma pauliGroupSet_finite (n : ℕ) : (pauliGroupSet n).Finite := by
  have hsub : pauliGroupSet n ⊆
      Set.range (fun t : Fin 4 × Bits n × Bits n => Complex.I ^ (t.1 : ℕ) • pauliMatrix t.2.1 t.2.2) := by
    rintro P ⟨c, a, b, rfl⟩
    exact ⟨(c, a, b), rfl⟩
  exact (Set.finite_range _).subset hsub

private lemma isCliffordUnitary_star {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U) :
    IsCliffordUnitary (star U) := by
  have hU_mem := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hU_mem' := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hstar_unitary : star U ∈ Matrix.unitaryGroup (Bits n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [star_star] using hU_mem'
  refine ⟨hstar_unitary, fun Q hQ => ?_⟩
  haveI : Finite (pauliGroupSet n) := (pauliGroupSet_finite n).to_subtype
  let f : pauliGroupSet n → pauliGroupSet n := fun P => ⟨U * P.1 * star U, hU.2 P.1 P.2⟩
  have hinj : Function.Injective f := by
    intro P₁ P₂ h
    have heq : U * P₁.1 * star U = U * P₂.1 * star U := congrArg Subtype.val h
    apply Subtype.ext
    have h1 := congrArg (fun M => star U * M * U) heq
    simp only [← Matrix.mul_assoc, hU_mem', Matrix.one_mul] at h1
    simpa only [Matrix.mul_assoc, hU_mem', Matrix.mul_one] using h1
  obtain ⟨P, hP⟩ := Finite.surjective_of_injective hinj ⟨Q, hQ⟩
  have hQeq : U * P.1 * star U = Q := congrArg Subtype.val hP
  have hres : star U * Q * star (star U) = P.1 := by
    rw [← hQeq, star_star]
    simp only [← Matrix.mul_assoc, hU_mem', Matrix.one_mul]
    simp only [Matrix.mul_assoc, hU_mem', Matrix.mul_one]
  rw [hres]
  exact P.2

private lemma isSignedPauli_conj {n : ℕ} {U g : Op n}
    (hU : IsCliffordUnitary U) (hg : IsSignedPauli g) :
    IsSignedPauli (Uᴴ * g * U) := by
  obtain ⟨p, hp⟩ := hg
  have hg_mem : g ∈ pauliGroupSet n := by
    rw [pauliGroupSet_eq_pauliGroup]
    rcases hp with rfl | rfl
    · exact ⟨0, p, by simp⟩
    · exact ⟨2, p, by simp [Complex.I_sq]⟩
  have hg_herm : gᴴ = g := by
    rcases hp with rfl | rfl
    · exact pauliW_conjTranspose p
    · rw [Matrix.conjTranspose_neg, pauliW_conjTranspose]
  have hstar := isCliffordUnitary_star hU
  have hconj_mem : Uᴴ * g * U ∈ pauliGroup n := by
    rw [← pauliGroupSet_eq_pauliGroup]
    simpa [Matrix.star_eq_conjTranspose, star_star] using hstar.2 g hg_mem
  obtain ⟨c, q, hcq⟩ := hconj_mem
  have hconj_herm : (Uᴴ * g * U)ᴴ = Uᴴ * g * U := by
    simp [Matrix.conjTranspose_mul, hg_herm, Matrix.mul_assoc]
  have hphase : conj (Complex.I ^ c.val) = Complex.I ^ c.val := by
    have h1 : conj (Complex.I ^ c.val) • pauliW q = Complex.I ^ c.val • pauliW q := by
      calc conj (Complex.I ^ c.val) • pauliW q
          = (Complex.I ^ c.val • pauliW q)ᴴ := by rw [Matrix.conjTranspose_smul, pauliW_conjTranspose]; rfl
        _ = (Uᴴ * g * U)ᴴ := by rw [← hcq]
        _ = Uᴴ * g * U := hconj_herm
        _ = Complex.I ^ c.val • pauliW q := hcq
    have hne : ∃ y x, pauliW q y x ≠ 0 := by
      by_contra hall; push Not at hall
      exact pauliW_ne_zero q (Matrix.ext hall)
    rcases hne with ⟨y, x, hyx⟩
    have h2 : conj (Complex.I ^ c.val) * pauliW q y x = Complex.I ^ c.val * pauliW q y x := by
      simpa using congrArg (fun M : Op n => M y x) h1
    exact mul_right_cancel₀ hyx h2
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ⟨q, Or.inl (by simpa using hcq)⟩
  | 1, _ =>
    exfalso
    simp only [pow_one, Complex.conj_I] at hphase
    have := congrArg Complex.im hphase; norm_num at this
  | 2, _ => exact ⟨q, Or.inr (by simpa [Complex.I_sq] using hcq)⟩
  | 3, _ =>
    exfalso
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
    rw [h3, map_neg, Complex.conj_I, neg_neg] at hphase
    have := congrArg Complex.im hphase; norm_num at this

/-! ### Elementary Clifford gates: `H_gate`, `S_gate`, `fanoutCNOT` -/

private lemma sum_bits_update {n : ℕ} (i₀ : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z : Bits n, (¬ ∀ j, j ≠ i₀ → z j = x j) → f z = 0) :
    (∑ z : Bits n, f z) = f (Function.update x i₀ false) + f (Function.update x i₀ true) := by
  have hne : Function.update x i₀ false ≠ Function.update x i₀ true := by
    intro h; have := congrFun h i₀; simp at this
  rw [← Finset.sum_subset (Finset.subset_univ ({Function.update x i₀ false, Function.update x i₀ true} : Finset (Bits n)))]
  · rw [Finset.sum_pair hne]
  · intro z _ hz
    apply hf
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases hz0 : z i₀
    · left; ext j; by_cases hj : j = i₀
      · subst hj; simp [hz0]
      · simp [hj, hall j hj]
    · right; ext j; by_cases hj : j = i₀
      · subst hj; simp [hz0]
      · simp [hj, hall j hj]

private noncomputable def hGate {n : ℕ} (i₀ : Fin n) : Op n :=
  Matrix.of fun y x =>
    if ∀ j, j ≠ i₀ → y j = x j then
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if y i₀ && x i₀ then -1 else 1)
    else 0

private lemma hGate_conjTranspose {n : ℕ} (i₀ : Fin n) : (hGate i₀)ᴴ = hGate i₀ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, hGate, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ i₀ → x j = y j
  · have h' : ∀ j, j ≠ i₀ → y j = x j := fun j hj => (h j hj).symm
    rw [if_pos h, if_pos h']
    cases y i₀ <;> cases x i₀ <;> simp
  · have h' : ¬ ∀ j, j ≠ i₀ → y j = x j := fun hh => h fun j hj => (hh j hj).symm
    rw [if_neg h, if_neg h', star_zero]

private lemma hGate_unitary {n : ℕ} (i₀ : Fin n) : hGate i₀ ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.star_eq_conjTranspose, hGate_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply]
  by_cases hother : ∀ j, j ≠ i₀ → y j = x j
  · rw [sum_bits_update i₀ x _ (fun z hz => by
      simp only [hGate, Matrix.of_apply]
      rw [if_neg hz, mul_zero])]
    have hf1 : ∀ j, j ≠ i₀ → y j = Function.update x i₀ false j := fun j hj => by simp [hj, hother j hj]
    have hf2 : ∀ j, j ≠ i₀ → Function.update x i₀ false j = x j := fun j hj => by simp [hj]
    have ht1 : ∀ j, j ≠ i₀ → y j = Function.update x i₀ true j := fun j hj => by simp [hj, hother j hj]
    have ht2 : ∀ j, j ≠ i₀ → Function.update x i₀ true j = x j := fun j hj => by simp [hj]
    simp only [hGate, Matrix.of_apply, Function.update_self]
    rw [if_pos hf1, if_pos hf2, if_pos ht1, if_pos ht2]
    have hsq : (Complex.ofReal ((Real.sqrt 2)⁻¹)) ^ 2 = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    by_cases hbit : y i₀ = x i₀
    · have heq : y = x := funext fun j => by by_cases hj : j = i₀; { subst hj; exact hbit }; exact hother j hj
      rw [if_pos heq, hbit]
      cases x i₀ <;>
        (simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_div];
         ring_nf; rw [hsq]; norm_num)
    · have hne : y ≠ x := fun h => hbit (congrFun h i₀)
      rw [if_neg hne]
      cases hy : y i₀ <;> cases hx : x i₀ <;> simp_all
  · have hne : y ≠ x := fun h => hother (fun j _ => congrFun h j)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro z _
    simp only [hGate, Matrix.of_apply]
    by_cases hz : ∀ j, j ≠ i₀ → y j = z j
    · have hz' : ¬ ∀ j, j ≠ i₀ → z j = x j := fun hzx => hother (fun j hj => (hz j hj).trans (hzx j hj))
      rw [if_neg hz', mul_zero]
    · rw [if_neg hz, zero_mul]

private lemma hGate_conj_pauliMatrix {n : ℕ} (i₀ : Fin n) (a b : Bits n) :
    hGate i₀ * pauliMatrix a b * (hGate i₀)ᴴ =
      (if a i₀ && b i₀ then (-1 : ℂ) else 1) •
        pauliMatrix (Function.update a i₀ (b i₀)) (Function.update b i₀ (a i₀)) := by
  rw [hGate_conjTranspose]
  let a' : Bits n := Function.update a i₀ (b i₀)
  let b' : Bits n := Function.update b i₀ (a i₀)
  show hGate i₀ * pauliMatrix a b * hGate i₀ = (if a i₀ && b i₀ then (-1 : ℂ) else 1) • pauliMatrix a' b'
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hother : ∀ j, j ≠ i₀ → y j = xor (a j) (x j)
  · have hsum1 :
        ∑ z : Bits n, (∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w z) * hGate i₀ z x =
        (∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w (Function.update x i₀ false)) *
          hGate i₀ (Function.update x i₀ false) x +
        (∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w (Function.update x i₀ true)) *
          hGate i₀ (Function.update x i₀ true) x := by
      exact sum_bits_update i₀ x _ (fun z hz => by
        simp only [hGate, Matrix.of_apply]
        rw [if_neg hz, mul_zero])
    rw [hsum1]
    have hinner : ∀ bx : Bool,
        ∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w (Function.update x i₀ bx) =
          hGate i₀ y (Function.update y i₀ false) * pauliMatrix a b (Function.update y i₀ false) (Function.update x i₀ bx) +
          hGate i₀ y (Function.update y i₀ true) * pauliMatrix a b (Function.update y i₀ true) (Function.update x i₀ bx) := by
      intro bx
      exact sum_bits_update i₀ y _ (fun w hw => by
        simp only [hGate, Matrix.of_apply]
        rw [if_neg (fun h => hw fun j hj => (h j hj).symm), zero_mul])
    rw [hinner false, hinner true]
    have hP_eval : ∀ by_ bx : Bool,
        pauliMatrix a b (Function.update y i₀ by_) (Function.update x i₀ bx) =
          (if by_ = xor (a i₀) bx then (if b i₀ && bx then (-1 : ℂ) else 1) else 0) *
          (∏ j ∈ Finset.univ.erase i₀, if b j && x j then (-1 : ℂ) else 1) := by
      intro by_ bx
      simp only [pauliMatrix, Matrix.of_apply]
      have hcond : (Function.update y i₀ by_ = fun i => xor (a i) (Function.update x i₀ bx i)) ↔
          by_ = xor (a i₀) bx := by
        constructor
        · intro h; simpa using congrFun h i₀
        · intro h; ext j; by_cases hj : j = i₀
          · subst hj; simpa using h
          · simp [hj, hother j hj]
      rw [← prod_ite_neg_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      by_cases hc : by_ = xor (a i₀) bx
      · rw [if_pos (hcond.mpr hc), if_pos hc, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      · rw [if_neg (mt hcond.mp hc), if_neg hc, zero_mul]
    rw [hP_eval false false, hP_eval true false, hP_eval false true, hP_eval true true]
    have hR : pauliMatrix a' b' y x =
        (if y i₀ = xor (b i₀) (x i₀) then (if a i₀ && x i₀ then (-1 : ℂ) else 1) else 0) *
        (∏ j ∈ Finset.univ.erase i₀, if b j && x j then (-1 : ℂ) else 1) := by
      simp only [pauliMatrix, Matrix.of_apply, a', b']
      have hcond : (y = fun i => xor (Function.update a i₀ (b i₀) i) (x i)) ↔ y i₀ = xor (b i₀) (x i₀) := by
        constructor
        · intro h; simpa using congrFun h i₀
        · intro h; ext j; by_cases hj : j = i₀
          · subst hj; simpa using h
          · simp [hj, hother j hj]
      rw [← prod_ite_neg_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      by_cases hc : y i₀ = xor (b i₀) (x i₀)
      · rw [if_pos (hcond.mpr hc), if_pos hc, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      · rw [if_neg (mt hcond.mp hc), if_neg hc, zero_mul]
    rw [hR]
    have hyf : ∀ j, j ≠ i₀ → y j = Function.update y i₀ false j := fun j hj => by simp [hj]
    have hyt : ∀ j, j ≠ i₀ → y j = Function.update y i₀ true j := fun j hj => by simp [hj]
    have hxf : ∀ j, j ≠ i₀ → Function.update x i₀ false j = x j := fun j hj => by simp [hj]
    have hxt : ∀ j, j ≠ i₀ → Function.update x i₀ true j = x j := fun j hj => by simp [hj]
    simp only [hGate, Matrix.of_apply, Function.update_self, one_div]
    rw [if_pos hyf, if_pos hyt, if_pos hxf, if_pos hxt]
    have hsq : (Complex.ofReal ((Real.sqrt 2)⁻¹)) ^ 2 = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    cases ha : a i₀ <;> cases hb : b i₀ <;> cases hy : y i₀ <;> cases hx : x i₀ <;>
      (simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
        mul_neg, neg_mul];
       ring_nf;
       try rw [hsq];
       try ring)
  · have hR0 : pauliMatrix a' b' y x = 0 := by
      simp only [pauliMatrix, Matrix.of_apply, a', b']
      rw [if_neg]
      intro h; apply hother; intro j hj
      simpa [hj] using congrFun h j
    rw [hR0, mul_zero]
    apply Finset.sum_eq_zero; intro z _
    by_cases hzx : ∀ j, j ≠ i₀ → z j = x j
    · rw [Finset.sum_eq_zero, zero_mul]; intro w _
      by_cases hyw : ∀ j, j ≠ i₀ → y j = w j
      · have hpw : pauliMatrix a b w z = 0 := by
          simp only [pauliMatrix, Matrix.of_apply]; rw [if_neg]
          intro h; apply hother; intro j hj
          rw [hyw j hj, congrFun h j, hzx j hj]
        rw [hpw, mul_zero]
      · simp only [hGate, Matrix.of_apply, if_neg hyw, zero_mul]
    · simp only [hGate, Matrix.of_apply, if_neg hzx, mul_zero]

private noncomputable def sGate {n : ℕ} (i₀ : Fin n) (d : Fin 4) : Op n :=
  Matrix.of fun y x => if y = x then (if x i₀ then Complex.I ^ d.val else 1) else 0

private lemma sGate_conjTranspose {n : ℕ} (i₀ : Fin n) (d : Fin 4) :
    (sGate i₀ d)ᴴ = Matrix.of fun y x => if y = x then (if x i₀ then conj (Complex.I ^ d.val) else 1) else 0 := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Complex.star_def, sGate, Matrix.of_apply]
  by_cases h : x = y
  · subst h; cases x i₀ <;> simp
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

private lemma I_pow_mul_conj (k : ℕ) : Complex.I ^ k * conj (Complex.I ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, Complex.conj_I]
    calc Complex.I ^ k * Complex.I * (conj (Complex.I ^ k) * -Complex.I)
        = (Complex.I ^ k * conj (Complex.I ^ k)) * -(Complex.I * Complex.I) := by ring
      _ = 1 * -(-1) := by rw [ih, Complex.I_mul_I]
      _ = 1 := by norm_num

private lemma sGate_unitary {n : ℕ} (i₀ : Fin n) (d : Fin 4) : sGate i₀ d ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, sGate_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply, sGate, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : y = x
    · subst h; cases hy0 : y i₀
      · simp
      · simp only [↓reduceIte]; exact I_pow_mul_conj d.val
    · rw [if_neg h, if_neg h, zero_mul]
  · intro z _ hzx; rw [if_neg hzx, mul_zero]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

private lemma sGate_conj_pauliMatrix {n : ℕ} (i₀ : Fin n) (d : Fin 4) (a b : Bits n) :
    sGate i₀ d * pauliMatrix a b * (sGate i₀ d)ᴴ =
      (if a i₀ = true then Complex.I ^ d.val else 1) •
        pauliMatrix a (if a i₀ = true ∧ d.val % 2 = 1 then Function.update b i₀ (!b i₀) else b) := by
  rw [sGate_conjTranspose]
  by_cases ha : a i₀ = true
  · simp only [ha, true_and, ↓reduceIte]
    let b' : Bits n := if d.val % 2 = 1 then Function.update b i₀ (!b i₀) else b
    show sGate i₀ d * pauliMatrix a b * (Matrix.of fun y x => if y = x then (if x i₀ then conj (Complex.I ^ d.val) else 1) else 0) = Complex.I ^ d.val • pauliMatrix a b'
    ext y x
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, sGate, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, pauliMatrix, Matrix.of_apply]
        by_cases hyx : y = fun i => xor (a i) (x i)
        · rw [if_pos hyx, if_pos hyx]
          have hyi : y i₀ = !x i₀ := by have := congrFun hyx i₀; simpa [ha] using this
          rw [hyi, ← prod_ite_neg_one, ← prod_ite_neg_one]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have hrest : (∏ j ∈ Finset.univ.erase i₀, if b j && x j then (-1 : ℂ) else 1) =
              (∏ j ∈ Finset.univ.erase i₀, if b' j && x j then (-1 : ℂ) else 1) := by
            apply Finset.prod_congr rfl; intro j hj
            have hne := (Finset.mem_erase.mp hj).1
            have hbj : b' j = b j := by dsimp only [b']; split_ifs; { exact Function.update_of_ne hne _ _ }; rfl
            rw [hbj]
          have hb'i : b' i₀ = if d.val % 2 = 1 then !b i₀ else b i₀ := by
            dsimp only [b']; split_ifs; { exact Function.update_self _ _ _ }; rfl
          rw [hrest, hb'i]
          rcases d with ⟨dv, hdv⟩
          have hc1 : conj (Complex.I ^ 1) = -Complex.I := by simp
          have hc2 : conj (Complex.I ^ 2) = -1 := by simp [Complex.I_sq]
          have h3 : Complex.I ^ 3 = -Complex.I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
          have hc3 : conj (Complex.I ^ 3) = Complex.I := by rw [h3, map_neg, Complex.conj_I, neg_neg]
          match dv, hdv with
          | 0, _ => cases hx0 : x i₀ <;> simp
          | 1, _ => cases hx0 : x i₀ <;> cases hb0 : b i₀ <;> simp [hc1] <;> ring
          | 2, _ => cases hx0 : x i₀ <;> cases hb0 : b i₀ <;> simp [Complex.I_sq] <;> ring
          | 3, _ => cases hx0 : x i₀ <;> cases hb0 : b i₀ <;> simp [h3, hc3] <;> ring
        · rw [if_neg hyx, if_neg hyx]; ring
      · intro w _ hwy; rw [if_neg (Ne.symm hwy), zero_mul]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    · intro z _ hzx; rw [if_neg hzx, mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  · have haf : a i₀ = false := by cases h : a i₀ <;> simp_all
    simp only [haf, Bool.false_eq_true, false_and, ↓reduceIte, one_smul]
    ext y x
    simp only [Matrix.mul_apply, sGate, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, pauliMatrix, Matrix.of_apply]
        by_cases hyx : y = fun i => xor (a i) (x i)
        · rw [if_pos hyx]
          have hyi : y i₀ = x i₀ := by have := congrFun hyx i₀; simpa [haf] using this
          rw [hyi]
          cases hx0 : x i₀
          · simp
          · simp only [↓reduceIte]
            calc Complex.I ^ d.val * (-1) ^ (Finset.univ.filter fun i => b i && x i).card * conj (Complex.I ^ d.val)
                = (Complex.I ^ d.val * conj (Complex.I ^ d.val)) * (-1) ^ (Finset.univ.filter fun i => b i && x i).card := by ring
              _ = (-1) ^ (Finset.univ.filter fun i => b i && x i).card := by rw [I_pow_mul_conj, one_mul]
        · rw [if_neg hyx, mul_zero, zero_mul]
      · intro w _ hwy; rw [if_neg (Ne.symm hwy), zero_mul]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    · intro z _ hzx; rw [if_neg hzx, mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim

private def fanoutMap {n : ℕ} (i₀ : Fin n) (mask : Bits n) (x : Bits n) : Bits n :=
  fun j => if j = i₀ then x j else xor (x j) (x i₀ && mask j)

private lemma fanoutMap_invol {n : ℕ} (i₀ : Fin n) (mask x : Bits n) :
    fanoutMap i₀ mask (fanoutMap i₀ mask x) = x := by
  ext j
  by_cases hj : j = i₀
  · subst hj; simp [fanoutMap]
  · simp only [fanoutMap, hj, ↓reduceIte]
    cases x i₀ <;> cases mask j <;> cases x j <;> rfl

private lemma fanoutMap_xor {n : ℕ} (i₀ : Fin n) (mask u v : Bits n) :
    fanoutMap i₀ mask (fun j => xor (u j) (v j)) =
      fun j => xor (fanoutMap i₀ mask u j) (fanoutMap i₀ mask v j) := by
  ext j
  by_cases hj : j = i₀
  · subst hj; simp [fanoutMap]
  · simp only [fanoutMap, hj, ↓reduceIte]
    cases u i₀ <;> cases v i₀ <;> cases mask j <;> cases u j <;> cases v j <;> rfl

private noncomputable def fanoutCNOT {n : ℕ} (i₀ : Fin n) (mask : Bits n) : Op n :=
  Matrix.of fun y x => if y = fanoutMap i₀ mask x then 1 else 0

private lemma fanoutCNOT_conjTranspose {n : ℕ} (i₀ : Fin n) (mask : Bits n) :
    (fanoutCNOT i₀ mask)ᴴ = fanoutCNOT i₀ mask := by
  ext y x
  simp only [Matrix.conjTranspose_apply, fanoutCNOT, Matrix.of_apply]
  have hiff : x = fanoutMap i₀ mask y ↔ y = fanoutMap i₀ mask x := by
    constructor <;> (intro h; rw [h, fanoutMap_invol])
  by_cases h : x = fanoutMap i₀ mask y
  · rw [if_pos h, if_pos (hiff.mp h), star_one]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

private lemma fanoutCNOT_unitary {n : ℕ} (i₀ : Fin n) (mask : Bits n) :
    fanoutCNOT i₀ mask ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, fanoutCNOT_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply, fanoutCNOT, Matrix.of_apply]
  rw [Finset.sum_eq_single (fanoutMap i₀ mask x)]
  · rw [if_pos rfl, mul_one, fanoutMap_invol]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma fanoutCNOT_conj_pauliMatrix {n : ℕ} (i₀ : Fin n) (mask u v : Bits n) :
    fanoutCNOT i₀ mask * pauliMatrix u v * (fanoutCNOT i₀ mask)ᴴ =
      pauliMatrix (fanoutMap i₀ mask u)
        (Function.update v i₀ (xor (v i₀) (decide ((Finset.univ.filter fun j : Fin n => j ≠ i₀ ∧ v j && mask j).card % 2 = 1)))) := by
  rw [fanoutCNOT_conjTranspose]
  let par : Bool := decide ((Finset.univ.filter fun j : Fin n => j ≠ i₀ ∧ v j && mask j).card % 2 = 1)
  let v' : Bits n := Function.update v i₀ (xor (v i₀) par)
  show fanoutCNOT i₀ mask * pauliMatrix u v * fanoutCNOT i₀ mask = pauliMatrix (fanoutMap i₀ mask u) v'
  ext y x
  simp only [Matrix.mul_apply, fanoutCNOT, Matrix.of_apply]
  rw [Finset.sum_eq_single (fanoutMap i₀ mask x)]
  · rw [if_pos rfl, mul_one]
    rw [Finset.sum_eq_single (fanoutMap i₀ mask y)]
    · rw [if_pos (fanoutMap_invol i₀ mask y).symm, one_mul]
      simp only [pauliMatrix, Matrix.of_apply]
      have hcond : (fanoutMap i₀ mask y = fun i => xor (u i) (fanoutMap i₀ mask x i)) ↔
          y = fun i => xor (fanoutMap i₀ mask u i) (x i) := by
        constructor
        · intro h
          have h1 := congrArg (fanoutMap i₀ mask) h
          rw [fanoutMap_invol, fanoutMap_xor, fanoutMap_invol] at h1
          exact h1
        · intro h
          rw [h, fanoutMap_xor, fanoutMap_invol]
      by_cases hc : y = fun i => xor (fanoutMap i₀ mask u i) (x i)
      · rw [if_pos (hcond.mpr hc), if_pos hc, ← prod_ite_neg_one, ← prod_ite_neg_one]
        cases hx0 : x i₀
        · apply Finset.prod_congr rfl; intro j _
          by_cases hj : j = i₀
          · subst hj; simp [fanoutMap, hx0, v']
          · simp [fanoutMap, hj, hx0, v']
        · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have hsplit : (∏ j ∈ Finset.univ.erase i₀, if v j && fanoutMap i₀ mask x j then (-1 : ℂ) else 1) =
              (∏ j ∈ Finset.univ.erase i₀, if v j && x j then (-1 : ℂ) else 1) *
              (∏ j ∈ Finset.univ.erase i₀, if v j && mask j then (-1 : ℂ) else 1) := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro j hj
            have hne := (Finset.mem_erase.mp hj).1
            simp only [fanoutMap, hne, ↓reduceIte, hx0, Bool.true_and]
            cases v j <;> cases x j <;> cases mask j <;> norm_num
          rw [hsplit]
          have hpar_eq : (∏ j ∈ Finset.univ.erase i₀, if v j && mask j then (-1 : ℂ) else 1) =
              if par then (-1 : ℂ) else 1 := by
            have hfilt : (Finset.univ.erase i₀).filter (fun j => v j && mask j) =
                Finset.univ.filter (fun j : Fin n => j ≠ i₀ ∧ v j && mask j) := by
              ext j; simp [and_comm]
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hfilt]
            set m := (Finset.univ.filter fun j : Fin n => j ≠ i₀ ∧ v j && mask j).card
            change (-1 : ℂ) ^ m = if decide (m % 2 = 1) = true then -1 else 1
            rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
            · rw [if_neg (by simp [h0]), ← Nat.div_add_mod m 2, h0, add_zero, pow_mul]; norm_num
            · rw [if_pos (by simp [h1]), ← Nat.div_add_mod m 2, h1, pow_add, pow_mul]; norm_num
          have hrest : (∏ j ∈ Finset.univ.erase i₀, if v' j && x j then (-1 : ℂ) else 1) =
              (∏ j ∈ Finset.univ.erase i₀, if v j && x j then (-1 : ℂ) else 1) := by
            apply Finset.prod_congr rfl; intro j hj
            simp [v', (Finset.mem_erase.mp hj).1]
          rw [hpar_eq, hrest]
          simp only [fanoutMap, ↓reduceIte, hx0, v', Function.update_self, Bool.and_true]
          cases v i₀ <;> cases par <;> simp <;> ring
      · rw [if_neg (mt hcond.mp hc), if_neg hc]
    · intro w _ hw
      rw [if_neg (fun h => hw (by rw [h, fanoutMap_invol])), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim


/-! ### Exact Clifford-conjugation algebra & proof of Lemma 2.4 -/

private lemma hGate_isClifford {n : ℕ} (i₀ : Fin n) : IsCliffordUnitary (hGate i₀) := by
  refine ⟨hGate_unitary i₀, ?_⟩
  rintro P ⟨c, a, b, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, hGate_conj_pauliMatrix, smul_smul]
  refine ⟨⟨(c.val + (if a i₀ && b i₀ then 2 else 0)) % 4, Nat.mod_lt _ (by omega)⟩,
    Function.update a i₀ (b i₀), Function.update b i₀ (a i₀), ?_⟩
  congr 1
  rw [← I_pow_mod_four, pow_add]
  cases a i₀ <;> cases b i₀ <;> simp [Complex.I_sq]

private lemma sGate_isClifford {n : ℕ} (i₀ : Fin n) (d : Fin 4) : IsCliffordUnitary (sGate i₀ d) := by
  refine ⟨sGate_unitary i₀ d, ?_⟩
  rintro P ⟨c, a, b, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, sGate_conj_pauliMatrix, smul_smul]
  by_cases ha : a i₀ = true
  · simp only [ha, true_and, ↓reduceIte]
    refine ⟨⟨(c.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩, a,
      (if d.val % 2 = 1 then Function.update b i₀ (!b i₀) else b), ?_⟩
    congr 1; rw [← I_pow_mod_four, pow_add]
  · have haf : a i₀ = false := by cases h : a i₀ <;> simp_all
    simp only [haf, Bool.false_eq_true, false_and, ↓reduceIte, mul_one]
    exact ⟨c, a, b, rfl⟩

private lemma fanoutCNOT_isClifford {n : ℕ} (i₀ : Fin n) (mask : Bits n) :
    IsCliffordUnitary (fanoutCNOT i₀ mask) := by
  refine ⟨fanoutCNOT_unitary i₀ mask, ?_⟩
  rintro P ⟨c, u, v, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, fanoutCNOT_conj_pauliMatrix]
  exact ⟨c, _, _, rfl⟩

private lemma conjClass_one {n : ℕ} (p : PBar n) : ConjClass (1 : Op n) p p :=
  ⟨0, by simp⟩

private lemma conjClass_mul {n : ℕ} {U V : Op n} {p q r : PBar n}
    (h1 : ConjClass U p q) (h2 : ConjClass V q r) : ConjClass (V * U) p r := by
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  refine ⟨⟨(c₁.val + c₂.val) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
  calc (V * U) * pauliW p * (V * U)ᴴ
      = V * (U * pauliW p * Uᴴ) * Vᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = V * (Complex.I ^ c₁.val • pauliW q) * Vᴴ := by rw [hc₁]
    _ = Complex.I ^ c₁.val • (V * pauliW q * Vᴴ) := by simp [Matrix.mul_smul, Matrix.smul_mul]
    _ = Complex.I ^ c₁.val • (Complex.I ^ c₂.val • pauliW r) := by rw [hc₂]
    _ = Complex.I ^ ((c₁.val + c₂.val) % 4) • pauliW r := by
          rw [smul_smul, ← pow_add, I_pow_mod_four]

private lemma conjClass_star {n : ℕ} {U : Op n} {p q : PBar n}
    (hU : IsCliffordUnitary U) (h : ConjClass U p q) : ConjClass (star U) q p := by
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨(4 - c.val) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
  have h1 : star U * (U * pauliW p * Uᴴ) * U = Complex.I ^ c.val • (star U * pauliW q * U) := by
    rw [hc, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : star U * (U * pauliW p * Uᴴ) * U = pauliW p := by
    rw [← Matrix.star_eq_conjTranspose]
    simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hU1, Matrix.mul_one]
  rw [h2] at h1
  have h3 := congrArg (fun M : Op n => Complex.I ^ ((4 - c.val) % 4) • M) h1.symm
  rw [smul_smul, ← pow_add, I_pow_mod_four] at h3
  have hmod : ((4 - c.val) % 4 + c.val) % 4 = 0 := by omega
  rw [hmod, pow_zero, one_smul] at h3
  simpa [Matrix.star_eq_conjTranspose] using h3

private lemma pauliW_eq_smul_iff {n : ℕ} (c₁ c₂ : Fin 4) (p q : PBar n)
    (h : Complex.I ^ c₁.val • pauliW p = Complex.I ^ c₂.val • pauliW q) : p = q := by
  -- Compare column `0` to get `p.1 = q.1`
  have ha : toBits p.1 = toBits q.1 := by
    by_contra hne
    have hval := congrArg (fun M : Op n => M (toBits p.1) (fun _ => false)) h
    simp only [Matrix.smul_apply, smul_eq_mul, pauliW, Matrix.of_apply] at hval
    have hL : Complex.I ^ c₁.val * ∏ i : Fin n, sigma1 (p.1 i) (p.2 i) (toBits p.1 i) false ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_
      rw [Finset.prod_ne_zero_iff]; intro i _
      rw [sigma1_factor]; simp [toBits, Complex.I_ne_zero]
    have hR : ∏ i : Fin n, sigma1 (q.1 i) (q.2 i) (toBits p.1 i) false = 0 := by
      have hex : ∃ i : Fin n, toBits p.1 i ≠ toBits q.1 i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨i, hi⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [sigma1_factor]; simp only [Bool.xor_false]
      change Complex.I ^ ((q.1 i).val * (q.2 i).val) * (if toBits p.1 i = toBits q.1 i then _ else 0) = 0
      rw [if_neg hi, mul_zero]
    rw [hR, mul_zero] at hval
    exact hL hval
  have hp1 : p.1 = q.1 := by
    ext i; have := congrFun ha i
    rw [← bit_decide_eq (p.1 i), ← bit_decide_eq (q.1 i)]; exact congrArg bit this
  -- Now compare ratio on `x = 0` vs `x = e_j` to get `p.2 = q.2`!
  have hp2 : p.2 = q.2 := by
    ext j
    let e_j : Bits n := Function.update (fun _ => false) j true
    let y0 : Bits n := toBits p.1
    let yj : Bits n := fun i => xor (y0 i) (e_j i)
    have h0 := congrArg (fun M : Op n => M y0 (fun _ => false)) h
    have hj := congrArg (fun M : Op n => M yj e_j) h
    have heval : ∀ (r : PBar n) (x : Bits n), r.1 = p.1 →
        pauliW r (fun i => xor (y0 i) (x i)) x =
          (∏ i : Fin n, Complex.I ^ ((r.1 i).val * (r.2 i).val)) *
          (∏ i : Fin n, if decide (r.2 i = 1) && x i then (-1 : ℂ) else 1) := by
      intro r x hr1
      simp only [pauliW, Matrix.of_apply]
      simp_rw [sigma1_factor]
      rw [Finset.prod_mul_distrib]
      congr 1; apply Finset.prod_congr rfl; intro i _
      simp [y0, toBits, hr1]
    have h0p := heval p (fun _ => false) rfl
    have h0q := heval q (fun _ => false) hp1.symm
    have hjp := heval p e_j rfl
    have hjq := heval q e_j hp1.symm
    have hy0_eq : (fun i => xor (y0 i) false) = y0 := funext fun i => Bool.xor_false _
    rw [hy0_eq] at h0p h0q
    simp only [Matrix.smul_apply, smul_eq_mul] at h0 hj
    rw [h0p, h0q] at h0
    rw [hjp, hjq] at hj
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one] at h0
    have hprod_ej : ∀ (b : Fin n → ZMod 2),
        (∏ i : Fin n, if decide (b i = 1) && e_j i then (-1 : ℂ) else 1) =
          if b j = 1 then (-1 : ℂ) else 1 := by
      intro b
      rw [Finset.prod_eq_single j]
      · simp [e_j]
      · intro i _ hij; simp [e_j, hij]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    rw [hprod_ej p.2, hprod_ej q.2] at hj
    rw [← mul_assoc, ← mul_assoc, h0] at hj
    have hnz : Complex.I ^ c₂.val * ∏ i : Fin n, Complex.I ^ ((q.1 i).val * (q.2 i).val) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ Complex.I_ne_zero)
    have hsign := mul_left_cancel₀ hnz hj
    rcases zmod2_eq_0_or_1 (p.2 j) with hpj | hpj <;>
    rcases zmod2_eq_0_or_1 (q.2 j) with hqj | hqj <;>
      simp [hpj, hqj, zmod2_0_ne_1] at hsign ⊢
    · norm_num at hsign
    · norm_num at hsign
  exact Prod.ext hp1 hp2

private lemma conjClass_unique {n : ℕ} {U : Op n} {p q₁ q₂ : PBar n}
    (h1 : ConjClass U p q₁) (h2 : ConjClass U p q₂) : q₁ = q₂ := by
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  exact pauliW_eq_smul_iff c₁ c₂ q₁ q₂ (hc₁.symm.trans hc₂)

private lemma pauliMatrix_mul_exists {n : ℕ} (a₁ b₁ a₂ b₂ : Bits n) :
    ∃ s : Fin 4, pauliMatrix a₁ b₁ * pauliMatrix a₂ b₂ =
      Complex.I ^ s.val • pauliMatrix (fun i => xor (a₁ i) (a₂ i)) (fun i => xor (b₁ i) (b₂ i)) := by
  let m := (Finset.univ.filter fun i : Fin n => b₁ i && a₂ i).card
  let s : Fin 4 := if m % 2 = 1 then 2 else 0
  refine ⟨s, ?_⟩
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => xor (a₂ i) (x i))]
  · simp only [↓reduceIte]
    have hcond : (y = fun i => xor (a₁ i) (xor (a₂ i) (x i))) ↔ (y = fun i => xor (xor (a₁ i) (a₂ i)) (x i)) := by
      constructor <;> (intro h; rw [h]; ext i; exact (Bool.xor_assoc _ _ _).symm ▸ rfl)
    by_cases hc : y = fun i => xor (xor (a₁ i) (a₂ i)) (x i)
    · rw [if_pos (hcond.mpr hc), if_pos hc, ← prod_ite_neg_one, ← prod_ite_neg_one, ← prod_ite_neg_one]
      rw [← Finset.prod_mul_distrib]
      have hs : Complex.I ^ s.val = (-1 : ℂ) ^ m := by
        dsimp only [s]
        rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
        · rw [if_neg (by omega), Fin.val_zero, pow_zero, ← Nat.div_add_mod m 2, h0, add_zero, pow_mul]; norm_num
        · rw [if_pos h1, show (2 : Fin 4).val = 2 by rfl, Complex.I_sq, ← Nat.div_add_mod m 2, h1, pow_add, pow_mul]; norm_num
      rw [hs, ← prod_ite_neg_one, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      cases b₁ i <;> cases b₂ i <;> cases a₂ i <;> cases x i <;> norm_num
    · rw [if_neg (mt hcond.mp hc), if_neg hc, zero_mul, mul_zero]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliW_mul_exists {n : ℕ} (p q : PBar n) :
    ∃ c : Fin 4, pauliW p * pauliW q = Complex.I ^ c.val • pauliW (p + q) := by
  obtain ⟨c₁, hc₁⟩ := pauliW_eq_smul_pauliMatrix p
  obtain ⟨c₂, hc₂⟩ := pauliW_eq_smul_pauliMatrix q
  obtain ⟨s, hs⟩ := pauliMatrix_mul_exists (toBits p.1) (toBits p.2) (toBits q.1) (toBits q.2)
  obtain ⟨c₃, hc₃⟩ := pauliW_eq_smul_pauliMatrix (p + q)
  have h1 : toBits (p + q).1 = fun i => xor (toBits p.1 i) (toBits q.1 i) := by
    ext i; dsimp [toBits]
    rcases zmod2_eq_0_or_1 (p.1 i) with h | h <;> rcases zmod2_eq_0_or_1 (q.1 i) with h' | h' <;>
      simp [h, h', zmod2_1_add_1, zmod2_0_ne_1]
  have h2 : toBits (p + q).2 = fun i => xor (toBits p.2 i) (toBits q.2 i) := by
    ext i; dsimp [toBits]
    rcases zmod2_eq_0_or_1 (p.2 i) with h | h <;> rcases zmod2_eq_0_or_1 (q.2 i) with h' | h' <;>
      simp [h, h', zmod2_1_add_1, zmod2_0_ne_1]
  rw [h1, h2] at hc₃
  let e : Fin 4 := ⟨(c₁.val + c₂.val + s.val + (4 - c₃.val)) % 4, Nat.mod_lt _ (by omega)⟩
  refine ⟨e, ?_⟩
  rw [hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, hs, hc₃]
  simp only [smul_smul, ← pow_add]
  congr 1
  rw [I_pow_mod_four, I_pow_mod_four (e.val + c₃.val)]
  congr 1; dsimp only [e]; omega

private lemma conjClass_exists {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U) (p : PBar n) :
    ∃ q : PBar n, ConjClass U p q := by
  have hmem : U * pauliW p * Uᴴ ∈ pauliGroup n := by
    rw [← pauliGroupSet_eq_pauliGroup, ← Matrix.star_eq_conjTranspose]
    exact hU.2 _ (pauliW_mem_pauliGroupSet p)
  obtain ⟨c, q, hcq⟩ := hmem
  exact ⟨q, c, hcq⟩

private lemma conjClass_zero {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U) : ConjClass U 0 0 := by
  have hW0 : pauliW (0 : PBar n) = 1 := by
    ext y x; simp only [pauliW, Matrix.of_apply, Matrix.one_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    simp_rw [sigma1_factor]
    simp only [zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false, Bool.false_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [prod_ite_eq_zero y x]; simp
  refine ⟨0, ?_⟩
  rw [Fin.val_zero, pow_zero, one_smul, hW0, Matrix.mul_one, ← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU.1

private lemma conjClass_add {n : ℕ} {U : Op n} {p₁ p₂ q₁ q₂ : PBar n}
    (hU : IsCliffordUnitary U) (h1 : ConjClass U p₁ q₁) (h2 : ConjClass U p₂ q₂) :
    ConjClass U (p₁ + p₂) (q₁ + q₂) := by
  have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  obtain ⟨d₁, hd₁⟩ := pauliW_mul_exists p₁ p₂
  obtain ⟨d₂, hd₂⟩ := pauliW_mul_exists q₁ q₂
  have hprod : U * (pauliW p₁ * pauliW p₂) * Uᴴ = (U * pauliW p₁ * Uᴴ) * (U * pauliW p₂ * Uᴴ) := by
    calc U * (pauliW p₁ * pauliW p₂) * Uᴴ
        = U * pauliW p₁ * (1 * (pauliW p₂ * Uᴴ)) := by simp [Matrix.mul_assoc]
      _ = U * pauliW p₁ * ((Uᴴ * U) * (pauliW p₂ * Uᴴ)) := by rw [hU1]
      _ = (U * pauliW p₁ * Uᴴ) * (U * pauliW p₂ * Uᴴ) := by simp [Matrix.mul_assoc]
  rw [hd₁, Matrix.mul_smul, Matrix.smul_mul, hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, hd₂, smul_smul, smul_smul] at hprod
  let e : Fin 4 := ⟨(c₁.val + c₂.val + d₂.val + (4 - d₁.val)) % 4, Nat.mod_lt _ (by omega)⟩
  refine ⟨e, ?_⟩
  have h3 := congrArg (fun M : Op n => Complex.I ^ ((4 - d₁.val) % 4) • M) hprod
  simp only [smul_smul, ← pow_add] at h3
  rw [I_pow_mod_four ((4 - d₁.val) % 4 + d₁.val)] at h3
  have h0 : ((4 - d₁.val) % 4 + d₁.val) % 4 = 0 := by omega
  rw [h0, pow_zero, one_smul] at h3
  rw [h3]; congr 1
  rw [I_pow_mod_four, I_pow_mod_four e.val]; congr 1; dsimp only [e]; omega

private lemma conjClass_commute {n : ℕ} {U : Op n} {p₁ p₂ q₁ q₂ : PBar n}
    (hU : IsCliffordUnitary U) (h1 : ConjClass U p₁ q₁) (h2 : ConjClass U p₂ q₂)
    (hcomm : PauliCommute p₁ p₂) : PauliCommute q₁ q₂ := by
  have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  have hmul : ∀ a b : PBar n, U * (pauliW a * pauliW b) * Uᴴ = (U * pauliW a * Uᴴ) * (U * pauliW b * Uᴴ) := by
    intro a b
    calc U * (pauliW a * pauliW b) * Uᴴ
        = U * pauliW a * ((Uᴴ * U) * (pauliW b * Uᴴ)) := by rw [hU1]; simp [Matrix.mul_assoc]
      _ = (U * pauliW a * Uᴴ) * (U * pauliW b * Uᴴ) := by simp [Matrix.mul_assoc]
  have hEq : (U * pauliW p₁ * Uᴴ) * (U * pauliW p₂ * Uᴴ) = (U * pauliW p₂ * Uᴴ) * (U * pauliW p₁ * Uᴴ) := by
    rw [← hmul, ← hmul, hcomm]
  rw [hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm (Complex.I ^ c₂.val)] at hEq
  exact smul_right_injective (Op n) (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ Complex.I_ne_zero)) hEq

private lemma conjClass_of_pauliMatrix {n : ℕ} {U : Op n} (p : PBar n) {c : Fin 4} {a' b' : Bits n}
    (h : U * pauliMatrix (toBits p.1) (toBits p.2) * Uᴴ = Complex.I ^ c.val • pauliMatrix a' b') :
    ConjClass U p (bitVec a', bitVec b') := by
  obtain ⟨c₁, hc₁⟩ := pauliW_eq_smul_pauliMatrix p
  obtain ⟨c₂, hc₂⟩ := pauliW_eq_smul_pauliMatrix (bitVec a', bitVec b')
  have ha : toBits (bitVec a') = a' := funext fun i => decide_bit_eq (a' i)
  have hb : toBits (bitVec b') = b' := funext fun i => decide_bit_eq (b' i)
  rw [ha, hb] at hc₂
  let e : Fin 4 := ⟨(c₁.val + c.val + (4 - c₂.val)) % 4, Nat.mod_lt _ (by omega)⟩
  refine ⟨e, ?_⟩
  rw [hc₁, Matrix.mul_smul, Matrix.smul_mul, h, hc₂, smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 1; rw [I_pow_mod_four, I_pow_mod_four (e.val + c₂.val)]; congr 1; dsimp only [e]; omega

private lemma hGate_conjClass {n : ℕ} (i₀ : Fin n) (p : PBar n) :
    ConjClass (hGate i₀) p (Function.update p.1 i₀ (p.2 i₀), Function.update p.2 i₀ (p.1 i₀)) := by
  have hm := hGate_conj_pauliMatrix i₀ (toBits p.1) (toBits p.2)
  have h1 : bitVec (Function.update (toBits p.1) i₀ (toBits p.2 i₀)) = Function.update p.1 i₀ (p.2 i₀) := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [bitVec, toBits, bit_decide_eq]
    · simp [bitVec, toBits, hj, bit_decide_eq]
  have h2 : bitVec (Function.update (toBits p.2) i₀ (toBits p.1 i₀)) = Function.update p.2 i₀ (p.1 i₀) := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [bitVec, toBits, bit_decide_eq]
    · simp [bitVec, toBits, hj, bit_decide_eq]
  rw [← h1, ← h2]
  refine conjClass_of_pauliMatrix p (c := if toBits p.1 i₀ && toBits p.2 i₀ then 2 else 0) ?_
  rw [hm]; congr 1
  cases toBits p.1 i₀ <;> cases toBits p.2 i₀ <;> simp [Complex.I_sq]

private lemma sGate1_conjClass {n : ℕ} (i₀ : Fin n) (p : PBar n) :
    ConjClass (sGate i₀ 1) p (p.1, Function.update p.2 i₀ (p.2 i₀ + p.1 i₀)) := by
  have hm := sGate_conj_pauliMatrix i₀ 1 (toBits p.1) (toBits p.2)
  have h1 : bitVec (toBits p.1) = p.1 := funext fun j => bit_decide_eq (p.1 j)
  have h2 : bitVec (if toBits p.1 i₀ = true ∧ (1 : Fin 4).val % 2 = 1 then
      Function.update (toBits p.2) i₀ (!(toBits p.2 i₀)) else toBits p.2) =
      Function.update p.2 i₀ (p.2 i₀ + p.1 i₀) := by
    ext j; by_cases hj : j = i₀
    · subst hj
      rcases zmod2_eq_0_or_1 (p.1 j) with ha | ha <;> rcases zmod2_eq_0_or_1 (p.2 j) with hb | hb <;>
        simp [bitVec, toBits, bit, ha, hb, zmod2_0_ne_1, zmod2_1_add_1]
    · split_ifs <;> simp [bitVec, toBits, hj, bit_decide_eq]
  rw [← h2, ← h1]
  refine conjClass_of_pauliMatrix p (c := if toBits p.1 i₀ = true then 1 else 0) ?_
  rw [hm, h1]; congr 1; by_cases ht : toBits p.1 i₀ = true <;> simp [ht]

private noncomputable def cnotGate {n : ℕ} (ctrl tgt : Fin n) : Op n :=
  fanoutCNOT ctrl (Function.update (fun _ => false) tgt true)

private lemma cnotGate_isClifford {n : ℕ} (ctrl tgt : Fin n) : IsCliffordUnitary (cnotGate ctrl tgt) :=
  fanoutCNOT_isClifford ctrl _

private lemma cnotGate_conjClass {n : ℕ} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) (p : PBar n) :
    ConjClass (cnotGate ctrl tgt) p
      (Function.update p.1 tgt (p.1 tgt + p.1 ctrl), Function.update p.2 ctrl (p.2 ctrl + p.2 tgt)) := by
  have hm := fanoutCNOT_conj_pauliMatrix ctrl (Function.update (fun _ => false) tgt true) (toBits p.1) (toBits p.2)
  have h1 : bitVec (fanoutMap ctrl (Function.update (fun _ => false) tgt true) (toBits p.1)) =
      Function.update p.1 tgt (p.1 tgt + p.1 ctrl) := by
    ext j; by_cases hj : j = tgt
    · subst hj
      have hne' : j ≠ ctrl := hne.symm
      rcases zmod2_eq_0_or_1 (p.1 j) with h1 | h1 <;> rcases zmod2_eq_0_or_1 (p.1 ctrl) with h2 | h2 <;>
        simp [bitVec, fanoutMap, toBits, bit, hne', h1, h2, zmod2_0_ne_1, zmod2_1_add_1]
    · by_cases hc : j = ctrl
      · subst hc; simp [bitVec, fanoutMap, toBits, hne, bit_decide_eq]
      · simp [bitVec, fanoutMap, toBits, hj, hc, bit_decide_eq]
  have hpar : decide ((Finset.univ.filter fun j : Fin n =>
      j ≠ ctrl ∧ toBits p.2 j && Function.update (fun _ => false) tgt true j).card % 2 = 1) = toBits p.2 tgt := by
    have hfilt : (Finset.univ.filter fun j : Fin n =>
        j ≠ ctrl ∧ toBits p.2 j && Function.update (fun _ => false) tgt true j) =
        if toBits p.2 tgt then {tgt} else ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j = tgt
      · subst hj; cases h : toBits p.2 j <;> simp [hne.symm, h]
      · cases h : toBits p.2 tgt <;> simp [hj]
    rw [hfilt]; cases toBits p.2 tgt <;> simp
  have h2 : bitVec (Function.update (toBits p.2) ctrl (xor (toBits p.2 ctrl)
      (decide ((Finset.univ.filter fun j : Fin n =>
        j ≠ ctrl ∧ toBits p.2 j && Function.update (fun _ => false) tgt true j).card % 2 = 1)))) =
      Function.update p.2 ctrl (p.2 ctrl + p.2 tgt) := by
    rw [hpar]
    ext j; by_cases hj : j = ctrl
    · subst hj
      rcases zmod2_eq_0_or_1 (p.2 j) with h1 | h1 <;> rcases zmod2_eq_0_or_1 (p.2 tgt) with h2 | h2 <;>
        simp [bitVec, toBits, bit, h1, h2, zmod2_0_ne_1, zmod2_1_add_1]
    · simp [bitVec, toBits, hj, bit_decide_eq]
  rw [← h1, ← h2]
  refine conjClass_of_pauliMatrix p (c := 0) ?_
  simpa [cnotGate] using hm

private lemma pauliCommute_zSingle_iff {n : ℕ} (i₀ : Fin n) (p : PBar n) :
    PauliCommute (zSingle i₀) p ↔ p.1 i₀ = 0 := by
  have hZ : pauliW (zSingle i₀) = pauliMatrix (fun _ => false) (Function.update (fun _ => false) i₀ true) := by
    ext y x
    simp only [pauliW, pauliMatrix, Matrix.of_apply, zSingle]
    simp_rw [sigma1_factor]
    simp only [Pi.zero_apply, zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false, Bool.false_xor]
    rw [prod_ite_eq_zero y x]
    by_cases hyx : y = x
    · rw [if_pos hyx, if_pos hyx, prod_ite_neg_one]
      congr 1; congr 1; ext j; by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj, Pi.single_eq_of_ne hj, zmod2_0_ne_1]
    · rw [if_neg hyx, if_neg hyx]
  obtain ⟨c, hc⟩ := pauliW_eq_smul_pauliMatrix p
  have hcomm_iff : PauliCommute (zSingle i₀) p ↔
      pauliW (zSingle i₀) * pauliMatrix (toBits p.1) (toBits p.2) =
        pauliMatrix (toBits p.1) (toBits p.2) * pauliW (zSingle i₀) := by
    unfold PauliCommute; rw [hc, Matrix.mul_smul, Matrix.smul_mul]
    exact ⟨fun h => smul_right_injective (Op n) (pow_ne_zero _ Complex.I_ne_zero) h, fun h => by rw [h]⟩
  rw [hcomm_iff, hZ]
  have hmul : ∀ (u v : Bits n),
      pauliMatrix (fun _ => false) (Function.update (fun _ => false) i₀ true) * pauliMatrix u v =
      (if u i₀ then (-1 : ℂ) else 1) • (pauliMatrix u v * pauliMatrix (fun _ => false) (Function.update (fun _ => false) i₀ true)) := by
    intro u v; ext y x
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
    · simp only [Bool.false_xor, ↓reduceIte]
      by_cases hyx : y = fun i => xor (u i) (x i)
      · rw [if_pos hyx, ← prod_ite_neg_one, ← prod_ite_neg_one, ← prod_ite_neg_one]
        have hpy : (∏ i : Fin n, if Function.update (fun _ => false) i₀ true i && y i then (-1 : ℂ) else 1) =
            if y i₀ then (-1 : ℂ) else 1 := by
          rw [Finset.prod_eq_single i₀] <;> simp +contextual
        have hpx : (∏ i : Fin n, if Function.update (fun _ => false) i₀ true i && x i then (-1 : ℂ) else 1) =
            if x i₀ then (-1 : ℂ) else 1 := by
          rw [Finset.prod_eq_single i₀] <;> simp +contextual
        rw [hpy, hpx]
        have hyi : y i₀ = xor (u i₀) (x i₀) := congrFun hyx i₀
        rw [hyi]
        cases u i₀ <;> cases x i₀ <;> simp <;> ring
      · rw [if_neg hyx, mul_zero, zero_mul, mul_zero]
    · intro z _ hzx; simp only [Bool.false_xor]
      have hzx' : z ≠ (fun i => x i) := hzx; rw [if_neg hzx', mul_zero]
    · intro h; exact (h (Finset.mem_univ x)).elim
    · intro z _ hzy; simp only [Bool.false_xor]
      have hzy' : y ≠ (fun i => z i) := Ne.symm hzy; rw [if_neg hzy', zero_mul]
    · intro h; exact (h (Finset.mem_univ y)).elim
  rw [hmul]
  constructor
  · intro heq
    rcases zmod2_eq_0_or_1 (p.1 i₀) with h0 | h1
    · exact h0
    · exfalso
      have ht : toBits p.1 i₀ = true := by simp [toBits, h1]
      rw [if_pos ht, neg_one_smul] at heq
      have h2 : (2 : ℂ) • (pauliMatrix (toBits p.1) (toBits p.2) *
          pauliMatrix (fun _ => false) (Function.update (fun _ => false) i₀ true)) = 0 := by
        ext r s
        have hrs := congrArg (fun M : Op n => M r s) heq
        simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hrs ⊢
        linear_combination -hrs
      have hzero : pauliMatrix (toBits p.1) (toBits p.2) *
          pauliMatrix (fun _ => false) (Function.update (fun _ => false) i₀ true) = 0 :=
        (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hent := congrArg (fun M : Op n => M (toBits p.1) (fun _ => false)) hzero
      simp only [Matrix.mul_apply, Matrix.zero_apply, pauliMatrix, Matrix.of_apply] at hent
      rw [Finset.sum_eq_single (fun _ => false)] at hent
      · simp at hent
      · intro z _ hz; simp [hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h0
    have hf : toBits p.1 i₀ = false := by simp [toBits, h0, zmod2_0_ne_1]
    rw [if_neg (by simp [hf]), one_smul]

/-- Helper: given `S : Finset (Fin n)`, `i₀ ∉ S`, and `p` with `p.1|_S = 0` and `(p.1 i₀, p.2 i₀) ≠ (0, 0)`,
there is a Clifford `U` fixing every `zSingle s` (`s ∈ S`) such that `ConjClass U p (zSingle i₀)`. -/
private lemma reduce_to_zSingle_outside {n : ℕ} (S : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∉ S)
    (p : PBar n) (hpS : ∀ s ∈ S, p.1 s = 0) (hpi₀ : p.1 i₀ ≠ 0 ∨ p.2 i₀ ≠ 0) :
    ∃ U : Op n, IsCliffordUnitary U ∧ (∀ s ∈ S, ConjClass U (zSingle s) (zSingle s)) ∧
      ConjClass U p (zSingle i₀) := by
  -- Step 1: Make `p.1 j = 0` for all `j` in a subset `T` disjoint from `S`, keeping `p.2 i₀ = 1`!
  have step1 : ∀ (T : Finset (Fin n)), (∀ j ∈ T, j ∉ S) → ∀ q : PBar n,
      (∀ s ∈ S, q.1 s = 0) → (q.1 i₀ ≠ 0 ∨ q.2 i₀ ≠ 0) →
      ∃ U : Op n, IsCliffordUnitary U ∧ (∀ s ∈ S, ConjClass U (zSingle s) (zSingle s)) ∧
        ∃ q' : PBar n, ConjClass U q q' ∧ (∀ s ∈ S, q'.1 s = 0) ∧
          (∀ j ∈ T, q'.1 j = 0) ∧ (∀ j ∉ T, q'.1 j = q.1 j ∧ q'.2 j = q.2 j) ∧
          (i₀ ∈ T → q'.2 i₀ = 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ q hqS _
      exact ⟨1, isCliffordUnitary_one n, fun s _ => conjClass_one _, q, conjClass_one _, hqS,
        by simp, fun _ _ => ⟨rfl, rfl⟩, by simp⟩
    | insert a T ha ih =>
      intro hTS q hqS hqi₀
      have haS : a ∉ S := hTS a (Finset.mem_insert_self a T)
      obtain ⟨U₁, hU₁, hfix₁, q₁, hq₁, hq₁S, hq₁T, hq₁out, hq₁i₀⟩ :=
        ih (fun j hj => hTS j (Finset.mem_insert_of_mem hj)) q hqS hqi₀
      have hq₁a : q₁.1 a = q.1 a ∧ q₁.2 a = q.2 a := hq₁out a ha
      -- Choose local Clifford `G` on qubit `a` (`a ∉ S`) to clear `q₁.1 a` to `0` (and set `q₂.2 a = 1` if `(q₁.1 a, q₁.2 a) ≠ (0,0)`)
      have hloc : ∃ G : Op n, IsCliffordUnitary G ∧ (∀ s ∈ S, ConjClass G (zSingle s) (zSingle s)) ∧
          ∃ q₂ : PBar n, ConjClass G q₁ q₂ ∧ q₂.1 a = 0 ∧
            (∀ j ≠ a, q₂.1 j = q₁.1 j ∧ q₂.2 j = q₁.2 j) ∧
            ((q₁.1 a ≠ 0 ∨ q₁.2 a ≠ 0) → q₂.2 a = 1) := by
        rcases zmod2_eq_0_or_1 (q₁.1 a) with hxa | hxa
        · refine ⟨1, isCliffordUnitary_one n, fun s _ => conjClass_one _, q₁, conjClass_one _, hxa,
            fun _ _ => ⟨rfl, rfl⟩, fun hne => ?_⟩
          rcases zmod2_eq_0_or_1 (q₁.2 a) with hza | hza
          · exact (hne.elim (fun h => h hxa) (fun h => h hza)).elim
          · exact hza
        · rcases zmod2_eq_0_or_1 (q₁.2 a) with hza | hza
          · refine ⟨hGate a, hGate_isClifford a, ?_, _, hGate_conjClass a q₁, by simp [hza], ?_, by simp [hxa]⟩
            · intro s hs; have hsa : s ≠ a := fun h => haS (h ▸ hs)
              have hupd : Function.update (Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) a 0 = Pi.single s (1 : ZMod 2) := by
                ext j; by_cases hj : j = a; { subst hj; simp [Pi.single_eq_of_ne hsa.symm] }; simp [hj]
              simpa [zSingle, hsa, Pi.single_eq_of_ne hsa.symm, hupd] using hGate_conjClass a (zSingle s)
            · intro j hj; simp [hj]
          · refine ⟨hGate a * sGate a 1, isCliffordUnitary_mul (hGate_isClifford a) (sGate_isClifford a 1), ?_,
              _, conjClass_mul (sGate1_conjClass a q₁) (hGate_conjClass a _),
              by simp [hxa, hza, zmod2_1_add_1], ?_, by simp [hxa]⟩
            · intro s hs; have hsa : s ≠ a := fun h => haS (h ▸ hs)
              have hupd : Function.update (Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) a 0 = Pi.single s (1 : ZMod 2) := by
                ext j; by_cases hj : j = a; { subst hj; simp [Pi.single_eq_of_ne hsa.symm] }; simp [hj]
              have hs1 : ConjClass (sGate a 1) (zSingle s) (zSingle s) := by
                simpa [zSingle, hsa, Pi.single_eq_of_ne hsa.symm, hupd] using sGate1_conjClass a (zSingle s)
              have hs2 : ConjClass (hGate a) (zSingle s) (zSingle s) := by
                simpa [zSingle, hsa, Pi.single_eq_of_ne hsa.symm, hupd] using hGate_conjClass a (zSingle s)
              exact conjClass_mul hs1 hs2
            · intro j hj; simp [hj]
      obtain ⟨G, hG, hGfix, q₂, hq₂, hq₂a, hq₂other, hq₂nz⟩ := hloc
      refine ⟨G * U₁, isCliffordUnitary_mul hG hU₁, fun s hs => conjClass_mul (hfix₁ s hs) (hGfix s hs),
        q₂, conjClass_mul hq₁ hq₂, ?_, ?_, ?_, ?_⟩
      · intro s hs; have hsa : s ≠ a := fun h => haS (h ▸ hs); rw [(hq₂other s hsa).1]; exact hq₁S s hs
      · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjT
        · exact hq₂a
        · have hja : j ≠ a := fun h => ha (h ▸ hjT); rw [(hq₂other j hja).1]; exact hq₁T j hjT
      · intro j hj; have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a T)
        have hjT : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
        exact ⟨(hq₂other j hja).1.trans (hq₁out j hjT).1, (hq₂other j hja).2.trans (hq₁out j hjT).2⟩
      · intro hiT; rcases Finset.mem_insert.mp hiT with rfl | hiT'
        · exact hq₂nz (by rw [hq₁a.1, hq₁a.2]; exact hqi₀)
        · have hia : i₀ ≠ a := fun h => ha (h ▸ hiT'); rw [(hq₂other i₀ hia).2]; exact hq₁i₀ hiT'
  obtain ⟨U₁, hU₁, hfix₁, q₁, hq₁, hq₁S, hq₁X, _, hq₁i₀⟩ :=
    step1 Sᶜ (fun j hj => Finset.mem_compl.mp hj) p hpS hpi₀
  have hq₁_x0 : q₁.1 = 0 := by
    ext j; by_cases hj : j ∈ S
    · exact hq₁S j hj
    · exact hq₁X j (Finset.mem_compl.mpr hj)
  have hq₁_zi₀ : q₁.2 i₀ = 1 := hq₁i₀ (Finset.mem_compl.mpr hi₀)
  -- Step 2: Clear `q₁.2 j` for every `j ∈ Finset.univ.erase i₀` using `cnotGate j i₀`!
  -- Notice `cnotGate j i₀` fixes `zSingle s` for ALL `s ∈ S` (since `i₀ ∉ S`, so `(zSingle s).2 i₀ = 0`!)
  have step2 : ∀ (R : Finset (Fin n)), i₀ ∉ R → ∀ q : PBar n, q.1 = 0 → q.2 i₀ = 1 →
      ∃ U : Op n, IsCliffordUnitary U ∧ (∀ s ∈ S, ConjClass U (zSingle s) (zSingle s)) ∧
        ∃ q' : PBar n, ConjClass U q q' ∧ q'.1 = 0 ∧ q'.2 i₀ = 1 ∧
          (∀ j ∈ R, q'.2 j = 0) ∧ (∀ j ∉ R, q'.2 j = q.2 j) := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _ q hx hz
      exact ⟨1, isCliffordUnitary_one n, fun s _ => conjClass_one _, q, conjClass_one _, hx, hz,
        by simp, fun _ _ => rfl⟩
    | insert a R ha ih =>
      intro hiR q hx hz
      have hai₀ : a ≠ i₀ := fun h => hiR (h ▸ Finset.mem_insert_self a R)
      have hiR' : i₀ ∉ R := fun h => hiR (Finset.mem_insert_of_mem h)
      obtain ⟨U, hU, hfix, q', hq', hq'x, hq'z, hq'R, hq'out⟩ := ih hiR' q hx hz
      rcases zmod2_eq_0_or_1 (q'.2 a) with h0 | h1
      · refine ⟨U, hU, hfix, q', hq', hq'x, hq'z, ?_, ?_⟩
        · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjR; { exact h0 }; exact hq'R j hjR
        · intro j hj; exact hq'out j (fun h => hj (Finset.mem_insert_of_mem h))
      · let G := cnotGate a i₀
        have hG : IsCliffordUnitary G := cnotGate_isClifford a i₀
        have hGfix : ∀ s ∈ S, ConjClass G (zSingle s) (zSingle s) := by
          intro s hs
          have hsi₀ : i₀ ≠ s := fun h => hi₀ (h ▸ hs)
          have h := cnotGate_conjClass a i₀ hai₀ (zSingle s)
          have h1' : Function.update (0 : Fin n → ZMod 2) i₀ ((0 : Fin n → ZMod 2) i₀ + (0 : Fin n → ZMod 2) a) = 0 := by
            ext j; by_cases hj : j = i₀ <;> simp [hj]
          have h2' : Function.update (Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) a ((Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) a + (Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) i₀) =
              (Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) := by
            ext j; by_cases hj : j = a
            · subst hj; simp [Pi.single_eq_of_ne hsi₀]
            · simp [hj]
          simpa [G, zSingle, h1', h2'] using h
        let q'' : PBar n := (0, Function.update q'.2 a 0)
        have hGq' : ConjClass G q' q'' := by
          have h := cnotGate_conjClass a i₀ hai₀ q'
          have h1' : Function.update q'.1 i₀ (q'.1 i₀ + q'.1 a) = 0 := by
            ext j; by_cases hj : j = i₀ <;> simp [hj, hq'x]
          have h2' : Function.update q'.2 a (q'.2 a + q'.2 i₀) = Function.update q'.2 a 0 := by
            rw [h1, hq'z, zmod2_1_add_1]
          simpa [G, q'', h1', h2'] using h
        refine ⟨G * U, isCliffordUnitary_mul hG hU, fun s hs => conjClass_mul (hfix s hs) (hGfix s hs),
          q'', conjClass_mul hq' hGq', rfl, by simp [q'', hai₀.symm, hq'z], ?_, ?_⟩
        · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjR
          · simp [q'']
          · have hja : j ≠ a := fun h => ha (h ▸ hjR); simp [q'', hja, hq'R j hjR]
        · intro j hj
          have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a R)
          have hjR : j ∉ R := fun h => hj (Finset.mem_insert_of_mem h)
          simp [q'', hja, hq'out j hjR]
  obtain ⟨U₂, hU₂, hfix₂, q₂, hq₂, hq₂x, hq₂z, hq₂R, _⟩ :=
    step2 (Finset.univ.erase i₀) (Finset.notMem_erase i₀ _) q₁ hq₁_x0 hq₁_zi₀
  have hq₂_eq : q₂ = zSingle i₀ := by
    refine Prod.ext hq₂x ?_
    ext j; by_cases hj : j = i₀
    · subst hj; simp [zSingle, hq₂z]
    · simp [zSingle, Pi.single_eq_of_ne hj, hq₂R j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
  rw [hq₂_eq] at hq₂
  exact ⟨U₂ * U₁, isCliffordUnitary_mul hU₂ hU₁, fun s hs => conjClass_mul (hfix₁ s hs) (hfix₂ s hs),
    conjClass_mul hq₁ hq₂⟩

private lemma swapGate_zSingle {n : ℕ} (i j : Fin n) :
    ∃ U : Op n, IsCliffordUnitary U ∧ ConjClass U (zSingle i) (zSingle j) := by
  by_cases hij : i = j
  · subst hij; exact ⟨1, isCliffordUnitary_one n, conjClass_one _⟩
  · let U := cnotGate i j * (cnotGate j i * cnotGate i j)
    refine ⟨U, isCliffordUnitary_mul (cnotGate_isClifford i j)
      (isCliffordUnitary_mul (cnotGate_isClifford j i) (cnotGate_isClifford i j)), ?_⟩
    have h1 : ConjClass (cnotGate i j) (zSingle i) (zSingle i) := by
      have h := cnotGate_conjClass i j hij (zSingle i)
      have heq : (Function.update (zSingle i).1 j ((zSingle i).1 j + (zSingle i).1 i),
          Function.update (zSingle i).2 i ((zSingle i).2 i + (zSingle i).2 j)) = zSingle i := by
        refine Prod.ext ?_ ?_
        · ext m; by_cases hm : m = j <;> simp [hm, zSingle]
        · ext m; by_cases hm : m = i
          · subst hm; simp [zSingle, Pi.single_eq_of_ne (Ne.symm hij)]
          · simp [hm, zSingle]
      rwa [heq] at h
    have h2 : ConjClass (cnotGate j i) (zSingle i) (zSingle i + zSingle j) := by
      have h := cnotGate_conjClass j i (Ne.symm hij) (zSingle i)
      have heq : (Function.update (zSingle i).1 i ((zSingle i).1 i + (zSingle i).1 j),
          Function.update (zSingle i).2 j ((zSingle i).2 j + (zSingle i).2 i)) = zSingle i + zSingle j := by
        refine Prod.ext ?_ ?_
        · ext m; by_cases hm : m = i <;> simp [hm, zSingle]
        · ext m; by_cases hm : m = j
          · subst hm; simp [zSingle, Pi.single_eq_of_ne (Ne.symm hij)]
          · by_cases hmi : m = i
            · subst hmi; simp [zSingle, hij]
            · simp [zSingle, hm, hmi, Pi.single_eq_of_ne hmi, Pi.single_eq_of_ne hm]
      rwa [heq] at h
    have h3 : ConjClass (cnotGate i j) (zSingle i + zSingle j) (zSingle j) := by
      have h := cnotGate_conjClass i j hij (zSingle i + zSingle j)
      have heq : (Function.update (zSingle i + zSingle j).1 j ((zSingle i + zSingle j).1 j + (zSingle i + zSingle j).1 i),
          Function.update (zSingle i + zSingle j).2 i ((zSingle i + zSingle j).2 i + (zSingle i + zSingle j).2 j)) = zSingle j := by
        refine Prod.ext ?_ ?_
        · ext m; by_cases hm : m = j <;> simp [hm, zSingle]
        · ext m; by_cases hm : m = i
          · subst hm; simp [zSingle, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij), zmod2_1_add_1]
          · simp [zSingle, hm, Pi.single_eq_of_ne hm]
      rwa [heq] at h
    exact conjClass_mul (conjClass_mul h1 h2) h3

private lemma lemma_2_4_part2_aux {n : ℕ} : ∀ (k : ℕ) (S : Finset (Fin n)) (p : Fin k → PBar n),
    (∀ i, ∀ s ∈ S, (p i).1 s = 0) →
    (∀ i j, PauliCommute (p i) (p j)) →
    (∀ c : Fin k → ZMod 2, (∀ j ∉ S, (∑ i, c i • p i).1 j = 0 ∧ (∑ i, c i • p i).2 j = 0) → c = 0) →
    ∃ U : Op n, IsCliffordUnitary U ∧ (∀ s ∈ S, ConjClass U (zSingle s) (zSingle s)) ∧
      ∃ σ : Fin k → Fin n, Function.Injective σ ∧ (∀ i, σ i ∉ S) ∧
        ∀ i, ConjClass U (p i) (zSingle (σ i)) := by
  intro k
  induction k with
  | zero =>
    intro S p _ _ _
    exact ⟨1, isCliffordUnitary_one n, fun s _ => conjClass_one _, Fin.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro S p hpS hcomm hlin
    -- Find `i₀ ∉ S` where `p 0` is nonzero
    have hi₀_ex : ∃ i₀ : Fin n, i₀ ∉ S ∧ ((p 0).1 i₀ ≠ 0 ∨ (p 0).2 i₀ ≠ 0) := by
      by_contra hall; push Not at hall
      have hc0 := hlin (Pi.single 0 1) (fun j hj => by
        have hsum : (∑ i : Fin (k + 1), (Pi.single (0 : Fin (k + 1)) (1 : ZMod 2) : Fin (k + 1) → ZMod 2) i • p i) = p 0 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact (h (Finset.mem_univ 0)).elim
        rw [hsum]; exact hall j hj)
      have := congrFun hc0 0; simp at this
    rcases hi₀_ex with ⟨i₀, hi₀S, hpi₀⟩
    obtain ⟨U₁, hU₁, hfix₁, hp0⟩ := reduce_to_zSingle_outside S i₀ hi₀S (p 0) (hpS 0) hpi₀
    -- Image `p' i` of `p i` under `U₁`
    have hex' : ∀ i : Fin (k + 1), ∃ q : PBar n, ConjClass U₁ (p i) q := fun i => conjClass_exists hU₁ (p i)
    let p' : Fin (k + 1) → PBar n := fun i => Classical.choose (hex' i)
    have hp'_conj : ∀ i, ConjClass U₁ (p i) (p' i) := fun i => Classical.choose_spec (hex' i)
    have hp'0 : p' 0 = zSingle i₀ := conjClass_unique (hp'_conj 0) hp0
    let S' : Finset (Fin n) := insert i₀ S
    have hp'_S' : ∀ i : Fin k, ∀ s ∈ S', (p' i.succ).1 s = 0 := by
      intro i s hs
      rw [← pauliCommute_zSingle_iff]
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · rw [← hp'0]; exact conjClass_commute hU₁ (hp'_conj 0) (hp'_conj i.succ) (hcomm 0 i.succ)
      · have hps : PauliCommute (zSingle s) (p i.succ) := (pauliCommute_zSingle_iff s _).mpr (hpS i.succ s hsS)
        exact conjClass_commute hU₁ (hfix₁ s hsS) (hp'_conj i.succ) hps
    have hp'_comm : ∀ i j : Fin k, PauliCommute (p' i.succ) (p' j.succ) := fun i j =>
      conjClass_commute hU₁ (hp'_conj i.succ) (hp'_conj j.succ) (hcomm i.succ j.succ)
    -- Show linear combinations of `p'` are the `U₁`-images of linear combinations of `p`
    have hconj_sum : ∀ {m : ℕ} (f g : Fin m → PBar n) (c : Fin m → ZMod 2),
        (∀ i, ConjClass U₁ (f i) (g i)) → ConjClass U₁ (∑ i, c i • f i) (∑ i, c i • g i) := by
      intro m f g c hfg
      have hT : ∀ (A : Finset (Fin m)), ConjClass U₁ (∑ i ∈ A, c i • f i) (∑ i ∈ A, c i • g i) := by
        intro A; induction A using Finset.induction_on with
        | empty => simp [conjClass_zero hU₁]
        | insert a A ha ihA =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hca : ConjClass U₁ (c a • f a) (c a • g a) := by
            rcases zmod2_eq_0_or_1 (c a) with h0 | h1
            · simp [h0, conjClass_zero hU₁]
            · simp [h1, hfg a]
          exact conjClass_add hU₁ hca ihA
      exact hT Finset.univ
    have hp'_lin : ∀ c : Fin k → ZMod 2,
        (∀ j ∉ S', (∑ i, c i • p' i.succ).1 j = 0 ∧ (∑ i, c i • p' i.succ).2 j = 0) → c = 0 := by
      intro c hc
      let qsum := ∑ i : Fin k, c i • p' i.succ
      -- Since `qsum.1|_S' = 0` and `qsum` is `0` outside `S'`, `qsum` is a sum of `zSingle s` for `s ∈ S'`!
      have hqsum_x : qsum.1 = 0 := by
        ext j; by_cases hj : j ∈ S'
        · show (∑ i : Fin k, c i • p' i.succ).1 j = 0
          have : ∀ A : Finset (Fin k), (∑ i ∈ A, c i • p' i.succ).1 j = 0 := by
            intro A; induction A using Finset.induction_on with
            | empty => simp
            | insert a A ha ihA =>
              rw [Finset.sum_insert ha]; simp [hp'_S' a j hj, ihA]
          exact this Finset.univ
        · exact (hc j hj).1
      -- Write `qsum = qsum.2 i₀ • zSingle i₀ + ∑_{s ∈ S} qsum.2 s • zSingle s`
      let zS : PBar n := ∑ s ∈ S, qsum.2 s • zSingle s
      have hqsum_eq : qsum = qsum.2 i₀ • zSingle i₀ + zS := by
        refine Prod.ext ?_ ?_
        · rw [hqsum_x]; ext j
          have hzSx : zS.1 j = 0 := by
            dsimp only [zS]
            have : ∀ A : Finset (Fin n), (∑ s ∈ A, qsum.2 s • zSingle s).1 j = 0 := by
              intro A; induction A using Finset.induction_on with
              | empty => simp
              | insert a A ha ihA => rw [Finset.sum_insert ha]; simp only [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ihA, add_zero]; simp [zSingle]
            exact this S
          simp [zSingle, hzSx]
        · ext j
          have hzSz : zS.2 j = if j ∈ S then qsum.2 j else 0 := by
            dsimp only [zS]
            have : ∀ A : Finset (Fin n), (∑ s ∈ A, qsum.2 s • zSingle s).2 j = if j ∈ A then qsum.2 j else 0 := by
              intro A; induction A using Finset.induction_on with
              | empty => simp
              | insert a A ha ihA =>
                rw [Finset.sum_insert ha]; simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ihA]
                by_cases hja : j = a
                · subst hja; simp [zSingle, ha]
                · simp [zSingle, Pi.single_eq_of_ne hja, hja]
            exact this S
          simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, zSingle, hzSz]
          by_cases hji : j = i₀
          · subst hji; simp [hi₀S]
          · simp only [Pi.single_eq_of_ne hji, mul_zero, zero_add]
            by_cases hjS : j ∈ S
            · simp [hjS]
            · simp only [hjS, ↓reduceIte]
              exact (hc j (fun hm => (Finset.mem_insert.mp hm).elim hji hjS)).2
      -- Pull back `qsum + qsum.2 i₀ • p' 0 = zS` via `U₁`!
      have hU₁_zS : ConjClass U₁ zS zS := by
        dsimp only [zS]
        have : ∀ A : Finset (Fin n), (∀ s ∈ A, s ∈ S) →
            ConjClass U₁ (∑ s ∈ A, qsum.2 s • zSingle s) (∑ s ∈ A, qsum.2 s • zSingle s) := by
          intro A; induction A using Finset.induction_on with
          | empty => intro _; simp [conjClass_zero hU₁]
          | insert a A ha ihA =>
            intro hAS; rw [Finset.sum_insert ha]
            have hca : ConjClass U₁ (qsum.2 a • zSingle a) (qsum.2 a • zSingle a) := by
              rcases zmod2_eq_0_or_1 (qsum.2 a) with h0 | h1
              · simp [h0, conjClass_zero hU₁]
              · simp [h1, hfix₁ a (hAS a (Finset.mem_insert_self a A))]
            exact conjClass_add hU₁ hca (ihA (fun s hs => hAS s (Finset.mem_insert_of_mem hs)))
        exact this S (fun _ h => h)
      let c_full : Fin (k + 1) → ZMod 2 := Fin.cons (qsum.2 i₀) c
      have himg : ConjClass U₁ (∑ i : Fin (k + 1), c_full i • p i) zS := by
        have h1 := hconj_sum p p' c_full hp'_conj
        have hsum_eq : (∑ i : Fin (k + 1), c_full i • p' i) = zS := by
          rw [Fin.sum_univ_succ]; simp only [c_full, Fin.cons_zero, Fin.cons_succ, hp'0]
          let a : ZMod 2 := qsum.2 i₀
          change a • zSingle i₀ + qsum = zS
          have hqsum_eq' : qsum = a • zSingle i₀ + zS := hqsum_eq
          rw [hqsum_eq', ← add_assoc]
          have htwice : a • zSingle i₀ + a • zSingle i₀ = 0 := by
            refine Prod.ext ?_ ?_
            · ext j; simp [zSingle]
            · ext j; simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply]
              rcases zmod2_eq_0_or_1 (a * (zSingle i₀).2 j) with h | h <;> simp [h, zmod2_1_add_1]
          rw [htwice, zero_add]
        rwa [hsum_eq] at h1
      have hpre_eq : (∑ i : Fin (k + 1), c_full i • p i) = zS := by
        have h1 := conjClass_star hU₁ himg
        have h2 := conjClass_star hU₁ hU₁_zS
        exact conjClass_unique h1 h2
      have hcfull0 : c_full = 0 := hlin c_full (fun j hj => by
        rw [hpre_eq]
        have hzSx : zS.1 j = 0 := by
          dsimp only [zS]
          have : ∀ A : Finset (Fin n), (∑ s ∈ A, qsum.2 s • zSingle s).1 j = 0 := by
            intro A; induction A using Finset.induction_on with
            | empty => simp
            | insert a A ha ihA => rw [Finset.sum_insert ha]; simp only [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ihA, add_zero]; simp [zSingle]
          exact this S
        have hzSz : zS.2 j = 0 := by
          dsimp only [zS]
          have : ∀ A : Finset (Fin n), j ∉ A → (∑ s ∈ A, qsum.2 s • zSingle s).2 j = 0 := by
            intro A; induction A using Finset.induction_on with
            | empty => intro _; simp
            | insert a A ha ihA =>
              intro hjA; rw [Finset.sum_insert ha]
              have hja : j ≠ a := fun h => hjA (h ▸ Finset.mem_insert_self a A)
              simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ihA (fun h => hjA (Finset.mem_insert_of_mem h)), add_zero]; simp [zSingle, Pi.single_eq_of_ne hja]
          exact this S hj
        exact ⟨hzSx, hzSz⟩)
      ext i; have := congrFun hcfull0 i.succ; simpa [c_full] using this
    obtain ⟨U₂, hU₂, hfix₂, σ', hσ'inj, hσ'S', hσ'conj⟩ := ih S' (fun i => p' i.succ) hp'_S' hp'_comm hp'_lin
    refine ⟨U₂ * U₁, isCliffordUnitary_mul hU₂ hU₁,
      fun s hs => conjClass_mul (hfix₁ s hs) (hfix₂ s (Finset.mem_insert_of_mem hs)),
      Fin.cons i₀ σ', ?_, ?_, ?_⟩
    · intro a b
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
      · rfl
      · exfalso; simp only [Fin.cons_zero, Fin.cons_succ] at hab
        exact hσ'S' b' (hab ▸ Finset.mem_insert_self i₀ S)
      · exfalso; simp only [Fin.cons_zero, Fin.cons_succ] at hab
        exact hσ'S' a' (hab.symm ▸ Finset.mem_insert_self i₀ S)
      · simp only [Fin.cons_succ] at hab; exact congrArg Fin.succ (hσ'inj hab)
    · intro i; refine Fin.cases hi₀S (fun i' => fun h => hσ'S' i' (Finset.mem_insert_of_mem h)) i
    · intro i; refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [Fin.cons_zero]
        exact conjClass_mul hp0 (hfix₂ i₀ (Finset.mem_insert_self i₀ S))
      · simp only [Fin.cons_succ]
        exact conjClass_mul (hp'_conj i'.succ) (hσ'conj i')

private noncomputable def pauliX {n : ℕ} (mask : Bits n) : Op n :=
  pauliMatrix mask (fun _ => false)

private lemma pauliX_conjTranspose {n : ℕ} (mask : Bits n) : (pauliX mask)ᴴ = pauliX mask := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliX, pauliMatrix, Matrix.of_apply, Bool.false_and,
    Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero]
  have hiff : x = (fun i => xor (mask i) (y i)) ↔ y = (fun i => xor (mask i) (x i)) := by
    constructor <;> (intro h; ext i; have hi := congrFun h i; revert hi; cases mask i <;> cases x i <;> cases y i <;> decide)
  by_cases h : x = fun i => xor (mask i) (y i)
  · rw [if_pos h, if_pos (hiff.mp h), star_one]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

private lemma pauliX_unitary {n : ℕ} (mask : Bits n) : pauliX mask ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliX_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply, pauliX, pauliMatrix, Matrix.of_apply, Bool.false_and,
    Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero]
  rw [Finset.sum_eq_single (fun i => xor (mask i) (x i))]
  · rw [if_pos rfl, mul_one]
    have hx : (fun i => xor (mask i) (xor (mask i) (x i))) = x := by
      ext i; cases mask i <;> cases x i <;> rfl
    rw [hx]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliX_isClifford {n : ℕ} (mask : Bits n) : IsCliffordUnitary (pauliX mask) := by
  refine ⟨pauliX_unitary mask, ?_⟩
  rintro P ⟨c, u, v, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, pauliX_conjTranspose]
  let m := (Finset.univ.filter fun i : Fin n => v i && mask i).card
  let c' : Fin 4 := ⟨(c.val + (if m % 2 = 1 then 2 else 0)) % 4, Nat.mod_lt _ (by omega)⟩
  refine ⟨c', u, v, ?_⟩
  have hphase : Complex.I ^ c'.val = Complex.I ^ c.val * (-1 : ℂ) ^ m := by
    change Complex.I ^ ((c.val + (if m % 2 = 1 then 2 else 0)) % 4) = _
    rw [← I_pow_mod_four, pow_add]; congr 1
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · rw [if_neg (by omega), pow_zero, ← Nat.div_add_mod m 2, h0, add_zero, pow_mul]; norm_num
    · rw [if_pos h1, Complex.I_sq, ← Nat.div_add_mod m 2, h1, pow_add, pow_mul]; norm_num
  rw [hphase, mul_smul]; congr 1
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliX, pauliMatrix, Matrix.of_apply,
    Bool.false_and, Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero]
  rw [Finset.sum_eq_single (fun i => xor (mask i) (x i))]
  · rw [if_pos rfl, mul_one]
    rw [Finset.sum_eq_single (fun i => xor (mask i) (y i))]
    · have hy : y = fun i => xor (mask i) (xor (mask i) (y i)) := by ext i; cases mask i <;> cases y i <;> rfl
      rw [if_pos hy, one_mul]
      have hcond : ((fun i => xor (mask i) (y i)) = fun i => xor (u i) (xor (mask i) (x i))) ↔
          (y = fun i => xor (u i) (x i)) := by
        constructor <;> (intro h; ext i; have hi := congrFun h i; revert hi; cases mask i <;> cases u i <;> cases x i <;> cases y i <;> decide)
      by_cases hc : y = fun i => xor (u i) (x i)
      · rw [if_pos (hcond.mpr hc), if_pos hc, ← prod_ite_neg_one, ← prod_ite_neg_one, ← prod_ite_neg_one]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _; dsimp only
        have hbool : ∀ a b c : Bool, (if (a && (b ^^ c)) = true then (-1 : ℂ) else 1) =
            (if (a && b) = true then (-1 : ℂ) else 1) * (if (a && c) = true then (-1 : ℂ) else 1) := by
          intro a b c; cases a <;> cases b <;> cases c <;> norm_num
        exact hbool (v i) (mask i) (x i)
      · rw [if_neg (mt hcond.mp hc), if_neg hc, mul_zero]
    · intro w _ hw; rw [if_neg (fun h => hw (by rw [h]; ext i; dsimp only; cases mask i <;> cases w i <;> rfl)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliX_conj_zSingle {n : ℕ} (mask : Bits n) (j : Fin n) :
    pauliX mask * pauliW (zSingle j) * (pauliX mask)ᴴ =
      (if mask j then (-1 : ℂ) else 1) • pauliW (zSingle j) := by
  rw [pauliX_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliX, pauliMatrix, Matrix.of_apply,
    Bool.false_and, Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero]
  rw [Finset.sum_eq_single (fun i => xor (mask i) (x i))]
  · rw [if_pos rfl, mul_one]
    rw [Finset.sum_eq_single (fun i => xor (mask i) (y i))]
    · have hy : y = fun i => xor (mask i) (xor (mask i) (y i)) := by ext i; cases mask i <;> cases y i <;> rfl
      rw [if_pos hy, one_mul]
      simp only [pauliW, Matrix.of_apply, zSingle]
      simp_rw [sigma1_factor]
      simp only [Pi.zero_apply, zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false, Bool.false_xor]
      rw [prod_ite_eq_zero, prod_ite_eq_zero]
      have hcond : ((fun i => xor (mask i) (y i)) = fun i => xor (mask i) (x i)) ↔ y = x := by
        constructor
        · intro h; ext i; have hi := congrFun h i; revert hi; cases mask i <;> cases x i <;> cases y i <;> decide
        · intro h; rw [h]
      by_cases hyx : y = x
      · rw [if_pos (hcond.mpr hyx), if_pos hyx, Finset.prod_eq_single j, Finset.prod_eq_single j]
        · simp only [Pi.single_eq_same, decide_true, Bool.true_and]
          cases mask j <;> cases x j <;> simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · rw [if_neg (mt hcond.mp hyx), if_neg hyx, mul_zero]
    · intro w _ hw; rw [if_neg (fun h => hw (by rw [h]; ext i; dsimp only; cases mask i <;> cases w i <;> rfl)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Lemma 2.4 (Clifford conjugation; arXiv:2610.06819v1, p. 8). -/
theorem lemma_2_4 (n : ℕ) :
    (∀ p q : PBar n, p ≠ 0 → q ≠ 0 → ∃ U : Op n, IsCliffordUnitary U ∧ ConjClass U p q) ∧
    (∀ (k : ℕ) (p : Fin k → PBar n), LinearIndependent (ZMod 2) p →
      (∀ i j, PauliCommute (p i) (p j)) →
      ∃ U : Op n, IsCliffordUnitary U ∧ ∃ σ : Fin k → Fin n, Function.Injective σ ∧
        ∀ i, ConjClass U (p i) (zSingle (σ i))) ∧
    (∀ H : Set (Op n), IsSignedPauliGroup H →
      ∀ (k : ℕ) (g : Fin k → Op n) (p : Fin k → PBar n), (∀ i, g i ∈ H) →
      (∀ i, g i = pauliW (p i) ∨ g i = -pauliW (p i)) → LinearIndependent (ZMod 2) p →
      ∃ U : Op n, IsCliffordUnitary U ∧ ∃ σ : Fin k → Fin n, Function.Injective σ ∧
        ∀ i, U * g i * Uᴴ = pauliW (zSingle (σ i))) := by
  have hpart2 : ∀ (k : ℕ) (p : Fin k → PBar n), LinearIndependent (ZMod 2) p →
      (∀ i j, PauliCommute (p i) (p j)) →
      ∃ U : Op n, IsCliffordUnitary U ∧ ∃ σ : Fin k → Fin n, Function.Injective σ ∧
        ∀ i, ConjClass U (p i) (zSingle (σ i)) := by
    intro k p hlin hcomm
    obtain ⟨U, hU, _, σ, hσ, _, hconj⟩ := lemma_2_4_part2_aux k ∅ p (by simp) hcomm (fun c hc => by
      have h0 : ∑ i : Fin k, c i • p i = 0 := by
        refine Prod.ext (funext fun j => (hc j (by simp)).1) (funext fun j => (hc j (by simp)).2)
      have hli := Fintype.linearIndependent_iff.mp hlin c h0
      exact funext hli)
    exact ⟨U, hU, σ, hσ, hconj⟩
  refine ⟨?_, hpart2, ?_⟩
  · -- Part 1: Transitivity on nonzero `PBar n`
    intro p q hp hq
    have hex_nz : ∀ r : PBar n, r ≠ 0 → ∃ i : Fin n, r.1 i ≠ 0 ∨ r.2 i ≠ 0 := by
      intro r hr; by_contra hall; push Not at hall
      exact hr (Prod.ext (funext fun i => (hall i).1) (funext fun i => (hall i).2))
    obtain ⟨ip, hip⟩ := hex_nz p hp
    obtain ⟨iq, hiq⟩ := hex_nz q hq
    obtain ⟨Up, hUp, _, hcp⟩ := reduce_to_zSingle_outside ∅ ip (by simp) p (by simp) hip
    obtain ⟨Uq, hUq, _, hcq⟩ := reduce_to_zSingle_outside ∅ iq (by simp) q (by simp) hiq
    obtain ⟨Us, hUs, hcs⟩ := swapGate_zSingle ip iq
    refine ⟨star Uq * (Us * Up),
      isCliffordUnitary_mul (isCliffordUnitary_star hUq) (isCliffordUnitary_mul hUs hUp),
      conjClass_mul (conjClass_mul hcp hcs) (conjClass_star hUq hcq)⟩
  · -- Part 3: Signed Hermitian Pauli group signs made positive
    intro H hH k g p hgH hgp hlin
    have hcomm : ∀ i j : Fin k, PauliCommute (p i) (p j) := by
      intro i j
      have hgc : g i * g j = g j * g i := hH.2.2.2.1 (g i) (hgH i) (g j) (hgH j)
      unfold PauliCommute
      rcases hgp i with hi | hi <;> rcases hgp j with hj | hj <;> rw [hi, hj] at hgc
      · exact hgc
      · simpa [Matrix.mul_neg, neg_mul] using hgc
      · simpa [Matrix.neg_mul, mul_neg] using hgc
      · simpa [Matrix.neg_mul, Matrix.mul_neg] using hgc
    obtain ⟨U₁, hU₁, σ, hσ, hconj⟩ := hpart2 k p hlin hcomm
    have hsigned : ∀ i : Fin k, U₁ * g i * U₁ᴴ = pauliW (zSingle (σ i)) ∨
        U₁ * g i * U₁ᴴ = -pauliW (zSingle (σ i)) := by
      intro i
      have hsp : IsSignedPauli (U₁ * g i * U₁ᴴ) := by
        have hs := isSignedPauli_conj (isCliffordUnitary_star hU₁) ⟨p i, hgp i⟩
        simpa [Matrix.star_eq_conjTranspose] using hs
      obtain ⟨q, hq⟩ := hsp
      have hcq : ConjClass U₁ (p i) q := by
        rcases hgp i with hgi | hgi
        · rw [hgi] at hq
          rcases hq with hpos | hneg
          · exact ⟨0, by simpa using hpos⟩
          · exact ⟨2, by simpa [Complex.I_sq] using hneg⟩
        · rw [hgi, Matrix.mul_neg, Matrix.neg_mul] at hq
          rcases hq with hpos | hneg
          · exact ⟨2, by
              have : U₁ * pauliW (p i) * U₁ᴴ = -pauliW q := by
                have := congrArg Neg.neg hpos; simpa using this
              simpa [Complex.I_sq] using this⟩
          · exact ⟨0, by
              have : U₁ * pauliW (p i) * U₁ᴴ = pauliW q := by
                have := congrArg Neg.neg hneg; simpa using this
              simpa using this⟩
      have hq_eq : q = zSingle (σ i) := conjClass_unique hcq (hconj i)
      rwa [hq_eq] at hq
    classical
    let mask : Bits n := fun j =>
      if h : ∃ i : Fin k, σ i = j then
        decide (U₁ * g (Classical.choose h) * U₁ᴴ = -pauliW (zSingle j))
      else false
    refine ⟨pauliX mask * U₁, isCliffordUnitary_mul (pauliX_isClifford mask) hU₁, σ, hσ, ?_⟩
    intro i
    have hmul : (pauliX mask * U₁) * g i * (pauliX mask * U₁)ᴴ =
        pauliX mask * (U₁ * g i * U₁ᴴ) * (pauliX mask)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul]
    have hmi : mask (σ i) = decide (U₁ * g i * U₁ᴴ = -pauliW (zSingle (σ i))) := by
      have hex : ∃ i' : Fin k, σ i' = σ i := ⟨i, rfl⟩
      simp only [mask, dif_pos hex]
      have hch : Classical.choose hex = i := hσ (Classical.choose_spec hex)
      rw [hch]
    rcases hsigned i with hpos | hneg
    · have hne : U₁ * g i * U₁ᴴ ≠ -pauliW (zSingle (σ i)) := by
        intro heq
        have h0 : (2 : ℂ) • pauliW (zSingle (σ i)) = 0 := by
          have h1 : pauliW (zSingle (σ i)) = -pauliW (zSingle (σ i)) := hpos.symm.trans heq
          ext r s; have hrs := congrArg (fun M : Op n => M r s) h1
          simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hrs ⊢
          linear_combination hrs
        exact pauliW_ne_zero _ ((smul_eq_zero.mp h0).resolve_left (by norm_num))
      rw [hpos, pauliX_conj_zSingle, hmi, decide_eq_false hne]; simp
    · rw [hneg, Matrix.mul_neg, Matrix.neg_mul, pauliX_conj_zSingle, hmi, decide_eq_true hneg]; simp


private lemma pauliW_mul_self {n : ℕ} (p : PBar n) : pauliW p * pauliW p = 1 := by
  have h1 : ∀ (a b : ZMod 2) (y x : Bool),
      ∑ z : Bool, sigma1 a b y z * sigma1 a b z x = if y = x then 1 else 0 := by
    intro a b y x
    rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
    rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
    cases y <;> cases x <;>
      simp [sigma1, bit, zmod2_val_0, zmod2_val_1, zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1, Complex.I_sq]
  ext y x
  simp only [Matrix.mul_apply, pauliW, Matrix.of_apply, Matrix.one_apply]
  calc ∑ z : Bits n, (∏ i, sigma1 (p.1 i) (p.2 i) (y i) (z i)) * (∏ i, sigma1 (p.1 i) (p.2 i) (z i) (x i))
      = ∑ z : Bits n, ∏ i, (sigma1 (p.1 i) (p.2 i) (y i) (z i) * sigma1 (p.1 i) (p.2 i) (z i) (x i)) := by
          congr 1; ext z; rw [Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ b : Bool, sigma1 (p.1 i) (p.2 i) (y i) b * sigma1 (p.1 i) (p.2 i) b (x i) := by
          rw [Fintype.prod_sum]
    _ = ∏ i : Fin n, (if y i = x i then (1 : ℂ) else 0) := by
          congr 1; ext i; exact h1 (p.1 i) (p.2 i) (y i) (x i)
    _ = if y = x then 1 else 0 := by
          by_cases hyx : y = x
          · subst hyx; simp
          · rw [if_neg hyx]
            have hex : ∃ i : Fin n, y i ≠ x i := by
              by_contra hall; push Not at hall; exact hyx (funext hall)
            obtain ⟨i, hi⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma pauliW_zero_eq_one {n : ℕ} : pauliW (0 : PBar n) = 1 := by
  ext y x; simp only [pauliW, Matrix.of_apply, Matrix.one_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  simp_rw [sigma1_factor]
  simp only [zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false, Bool.false_xor,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [prod_ite_eq_zero y x]; simp

private lemma pauliW_zSingle_mulVec {n : ℕ} (j : Fin n) (w : QState n) (x : Bits n) :
    (pauliW (zSingle j) *ᵥ w) x = (if x j then (-1 : ℂ) else 1) * w x := by
  simp only [Matrix.mulVec, dotProduct, pauliW, Matrix.of_apply, zSingle]
  rw [Finset.sum_eq_single x]
  · simp_rw [sigma1_factor]
    simp only [Pi.zero_apply, zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false,
      Bool.false_xor, ↓reduceIte]
    rw [Finset.prod_eq_single j]
    · simp only [Pi.single_eq_same, decide_true, Bool.true_and]
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · intro y _ hyx
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hyx (funext fun i => (hall i).symm)
    obtain ⟨i, hi⟩ := hex
    have h0 : (∏ k : Fin n, sigma1 ((0 : Fin n → ZMod 2) k) ((Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) k) (x k) (y k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [sigma1_factor]; simp [hi]
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ x)).elim

private lemma pauliX_mulVec_zeroState {n : ℕ} (x : Bits n) :
    pauliX x *ᵥ zeroState n = Pi.single x (1 : ℂ) := by
  ext y
  simp only [Matrix.mulVec, dotProduct, pauliX, pauliMatrix, Matrix.of_apply, zeroState,
    Bool.false_and, Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp only [↓reduceIte, mul_one]
    have hx : (fun i => xor (x i) false) = x := funext fun i => Bool.xor_false _
    rw [hx]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, Pi.single_eq_of_ne hyx]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma normSq_unitary_mulVec {n : ℕ} {U : Op n} (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (v : QState n) : normSq (U *ᵥ v) = normSq v := by
  have hU1 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hc : ∀ w : QState n, (normSq w : ℂ) = ∑ x : Bits n, star (w x) * w x := by
    intro w; simp only [normSq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  apply Complex.ofReal_injective
  rw [hc, hc]
  calc ∑ x : Bits n, star ((U *ᵥ v) x) * (U *ᵥ v) x
      = ∑ x : Bits n, (∑ y : Bits n, star (U x y) * star (v y)) * (∑ z : Bits n, U x z * v z) := by
          apply Finset.sum_congr rfl; intro x _
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    _ = ∑ y : Bits n, ∑ z : Bits n, star (v y) * ((Uᴴ * U) y z) * v z := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ y : Bits n, star (v y) * v y := by
          apply Finset.sum_congr rfl; intro y _
          rw [hU1, Finset.sum_eq_single y]
          · simp
          · intro z _ hzy; simp [Matrix.one_apply, Ne.symm hzy]
          · intro h; exact (h (Finset.mem_univ y)).elim

private lemma mem_fixedSpace_iff {n : ℕ} (H : Set (Op n)) (w : QState n) :
    w ∈ fixedSpace H ↔ ∀ g ∈ H, g *ᵥ w = w := by
  simp only [fixedSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero]

set_option maxHeartbeats 600000 in
/-- Lemma 3.1 (Dimension bound; arXiv:2610.06819v1, p. 11). If `C` is a stabilizer code of
dimension `d`, every `v ∈ C` satisfies `Λ_S(v)² ≤ d ‖v‖²` (eq. (3.1)). -/
theorem lemma_3_1 {n : ℕ} (C : Submodule ℂ (QState n)) (hC : IsStabilizerCode C)
    (v : QState n) (hv : v ∈ C) :
    lamS v ^ 2 ≤ (Module.finrank ℂ C : ℝ) * normSq v := by
  classical
  obtain ⟨H, hH, rfl⟩ := hC
  obtain ⟨h1H, hmulH, hspH, hcommH, hneg1H⟩ := hH
  -- Subspace `P ⊆ PBar n` of Pauli classes appearing in `H`
  let P : Submodule (ZMod 2) (PBar n) :=
    { carrier := {p | ∃ g ∈ H, g = pauliW p ∨ g = -pauliW p}
      zero_mem' := ⟨1, h1H, Or.inl pauliW_zero_eq_one.symm⟩
      add_mem' := by
        rintro p₁ p₂ ⟨g₁, hg₁H, hg₁⟩ ⟨g₂, hg₂H, hg₂⟩
        refine ⟨g₁ * g₂, hmulH g₁ hg₁H g₂ hg₂H, ?_⟩
        obtain ⟨q, hq⟩ := hspH (g₁ * g₂) (hmulH g₁ hg₁H g₂ hg₂H)
        obtain ⟨c, hc⟩ := pauliW_mul_exists p₁ p₂
        have hq_eq : q = p₁ + p₂ := by
          have hmul_c : ∃ d : Fin 4, g₁ * g₂ = Complex.I ^ d.val • pauliW (p₁ + p₂) := by
            rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
            · exact ⟨c, hc⟩
            · exact ⟨⟨(c.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, by
                rw [Matrix.mul_neg, hc, ← neg_smul, ← I_pow_mod_four, pow_add, Complex.I_sq]; ring_nf⟩
            · exact ⟨⟨(c.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, by
                rw [Matrix.neg_mul, hc, ← neg_smul, ← I_pow_mod_four, pow_add, Complex.I_sq]; ring_nf⟩
            · exact ⟨c, by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hc]⟩
          obtain ⟨d, hd⟩ := hmul_c
          rcases hq with hpos | hneg
          · exact pauliW_eq_smul_iff 0 d q (p₁ + p₂) (by simpa [hpos] using hd)
          · exact pauliW_eq_smul_iff 2 d q (p₁ + p₂) (by
              have : Complex.I ^ (2 : Fin 4).val • pauliW q = -pauliW q := by
                show Complex.I ^ 2 • pauliW q = -pauliW q; rw [Complex.I_sq, neg_one_smul]
              rw [this, ← hneg, hd])
        rwa [hq_eq] at hq
      smul_mem' := by
        rintro c p ⟨g, hgH, hg⟩
        rcases zmod2_eq_0_or_1 c with rfl | rfl
        · simpa using (⟨1, h1H, Or.inl pauliW_zero_eq_one.symm⟩ : ∃ g ∈ H, g = pauliW 0 ∨ g = -pauliW 0)
        · simpa using (⟨g, hgH, hg⟩ : ∃ g ∈ H, g = pauliW p ∨ g = -pauliW p) }
  let k : ℕ := Module.finrank (ZMod 2) P
  let b : Module.Basis (Fin k) (ZMod 2) P := Module.finBasis (ZMod 2) P
  let p : Fin k → PBar n := fun i => (b i).1
  have hlin : LinearIndependent (ZMod 2) p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hP0 : (∑ i : Fin k, c i • b i) = 0 := by
      apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]; exact hc
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c hP0
  let g : Fin k → Op n := fun i => Classical.choose (b i).2
  have hgH : ∀ i, g i ∈ H := fun i => (Classical.choose_spec (b i).2).1
  have hgp : ∀ i, g i = pauliW (p i) ∨ g i = -pauliW (p i) := fun i => (Classical.choose_spec (b i).2).2
  obtain ⟨U, hU, σ, hσ, hUg⟩ := (lemma_2_4 n).2.2 H ⟨h1H, hmulH, hspH, hcommH, hneg1H⟩ k g p hgH hgp hlin
  have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hU2 : U * Uᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU.1
  -- Key: `w ∈ fixedSpace H ↔ ∀ i, g i *ᵥ w = w`
  have hfix_gens : ∀ w : QState n, w ∈ fixedSpace H ↔ ∀ i : Fin k, g i *ᵥ w = w := by
    intro w
    rw [mem_fixedSpace_iff]
    refine ⟨fun hw i => hw (g i) (hgH i), fun hgw h hhH => ?_⟩
    obtain ⟨q, hq⟩ := hspH h hhH
    have hqP : q ∈ P := ⟨h, hhH, hq⟩
    let c : Fin k → ZMod 2 := b.repr ⟨q, hqP⟩
    have hsum_q : (∑ i : Fin k, c i • p i) = q := by
      have hrepr := b.sum_repr ⟨q, hqP⟩
      have hval := congrArg Subtype.val hrepr
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      exact hval
    -- Build ordered product via `Finset.induction_on` (commutative in `H`!)
    have hprod_aux : ∀ A : Finset (Fin k),
        ∃ hA : Op n, hA ∈ H ∧ (∃ d : Fin 4, hA = Complex.I ^ d.val • pauliW (∑ i ∈ A, c i • p i)) ∧
          hA *ᵥ w = w := by
      intro A; induction A using Finset.induction_on with
      | empty =>
        exact ⟨1, h1H, ⟨0, by simp [pauliW_zero_eq_one]⟩, Matrix.one_mulVec w⟩
      | insert a A ha ihA =>
        obtain ⟨hA, hAH, ⟨dA, hdA⟩, hAw⟩ := ihA
        rw [Finset.sum_insert ha]
        rcases zmod2_eq_0_or_1 (c a) with hc0 | hc1
        · exact ⟨hA, hAH, ⟨dA, by simpa [hc0] using hdA⟩, hAw⟩
        · refine ⟨g a * hA, hmulH (g a) (hgH a) hA hAH, ?_, by rw [← Matrix.mulVec_mulVec, hAw, hgw a]⟩
          obtain ⟨e, he⟩ := pauliW_mul_exists (p a) (∑ i ∈ A, c i • p i)
          rcases hgp a with hga | hga
          · refine ⟨⟨(dA.val + e.val) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
            rw [hga, hdA, Matrix.mul_smul, he, smul_smul, ← pow_add, I_pow_mod_four, hc1, one_smul]
          · refine ⟨⟨(dA.val + e.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
            rw [hga, hdA, Matrix.neg_mul, Matrix.mul_smul, he, smul_smul, ← neg_smul, hc1, one_smul]
            congr 1; rw [← I_pow_mod_four, pow_add, pow_add, Complex.I_sq]; ring
    obtain ⟨h', hh'H, ⟨d', hd'⟩, hh'w⟩ := hprod_aux Finset.univ
    rw [hsum_q] at hd'
    obtain ⟨q', hq'⟩ := hspH h' hh'H
    have hq'_eq : q' = q := by
      rcases hq' with hpos | hneg
      · exact pauliW_eq_smul_iff 0 d' q' q (by simpa [hpos] using hd')
      · exact pauliW_eq_smul_iff 2 d' q' q (by
          have : Complex.I ^ (2 : Fin 4).val • pauliW q' = -pauliW q' := by
            show Complex.I ^ 2 • pauliW q' = -pauliW q'; rw [Complex.I_sq, neg_one_smul]
          rw [this, ← hneg, hd'])
    rw [hq'_eq] at hq'
    have hh_eq : h = h' := by
      rcases hq with h1 | h1 <;> rcases hq' with h2 | h2
      · rw [h1, h2]
      · exfalso; apply hneg1H
        have hmul : h * h' = -1 := by rw [h1, h2, Matrix.mul_neg, pauliW_mul_self]
        rw [← hmul]; exact hmulH h hhH h' hh'H
      · exfalso; apply hneg1H
        have hmul : h * h' = -1 := by rw [h1, h2, Matrix.neg_mul, pauliW_mul_self]
        rw [← hmul]; exact hmulH h hhH h' hh'H
      · rw [h1, h2]
    rwa [hh_eq]
  -- Support set `B = {x : Bits n | ∀ i, x (σ i) = false}`
  let B : Finset (Bits n) := Finset.univ.filter fun x => ∀ i : Fin k, x (σ i) = false
  have hmem_iff : ∀ w : QState n, w ∈ fixedSpace H ↔ ∀ x : Bits n, x ∉ B → (U *ᵥ w) x = 0 := by
    intro w
    rw [hfix_gens]
    have hgi : ∀ i : Fin k, g i *ᵥ w = w ↔ pauliW (zSingle (σ i)) *ᵥ (U *ᵥ w) = U *ᵥ w := by
      intro i; constructor
      · intro h
        have h1 : (U * g i * Uᴴ) *ᵥ (U *ᵥ w) = U *ᵥ w := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU1, Matrix.mul_one,
            ← Matrix.mulVec_mulVec, h]
        rwa [hUg i] at h1
      · intro h
        rw [← hUg i] at h
        have h1 := congrArg (fun z : QState n => Uᴴ *ᵥ z) h
        have hL : Uᴴ *ᵥ ((U * g i * Uᴴ) *ᵥ (U *ᵥ w)) = g i *ᵥ w := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have hmat : Uᴴ * (U * g i * Uᴴ * U) = g i := by
            calc Uᴴ * (U * g i * Uᴴ * U)
                = Uᴴ * (U * g i * (Uᴴ * U)) := by rw [Matrix.mul_assoc (U * g i)]
              _ = Uᴴ * (U * g i) := by rw [hU1, Matrix.mul_one]
              _ = (Uᴴ * U) * g i := by rw [Matrix.mul_assoc]
              _ = g i := by rw [hU1, Matrix.one_mul]
          rw [Matrix.mul_assoc Uᴴ, hmat]
        have hR : Uᴴ *ᵥ (U *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
        rw [hL, hR] at h1; exact h1
    simp_rw [hgi]
    constructor
    · intro h x hxB
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hxB
      obtain ⟨i, hi⟩ := hxB
      have hxt : x (σ i) = true := by cases h' : x (σ i) <;> simp_all
      have hev := congrFun (h i) x
      rw [pauliW_zSingle_mulVec, if_pos hxt, neg_one_mul] at hev
      have h2 : (2 : ℂ) * (U *ᵥ w) x = 0 := by linear_combination -hev
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · intro h i; ext x
      rw [pauliW_zSingle_mulVec]
      cases hxi : x (σ i)
      · simp
      · have hxB : x ∉ B := by simp [B]; exact ⟨i, by simp [hxi]⟩
        simp [h x hxB]
  -- Stabilizer basis `{Uᴴ *ᵥ e_x : x ∈ B}` of `fixedSpace H`
  let sVec : Bits n → QState n := fun x => Uᴴ *ᵥ Pi.single x (1 : ℂ)
  have hs_stab : ∀ x : Bits n, IsStabilizerState (sVec x) := by
    intro x
    refine ⟨Uᴴ * pauliX x, ?_, ?_⟩
    · have hUc : IsCliffordUnitary Uᴴ := by
        rw [← Matrix.star_eq_conjTranspose]; exact isCliffordUnitary_star hU
      exact isCliffordUnitary_mul hUc (pauliX_isClifford x)
    · simp only [sVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_zeroState]
  have hUs : ∀ x : Bits n, U *ᵥ sVec x = Pi.single x (1 : ℂ) := by
    intro x; simp only [sVec, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  have hs_mem : ∀ x ∈ B, sVec x ∈ fixedSpace H := by
    intro x hxB; rw [hmem_iff]; intro y hyB
    rw [hUs, Pi.single_eq_of_ne (fun (h : y = x) => hyB (h ▸ hxB))]
  have hdecomp : ∀ w : QState n, w ∈ fixedSpace H → w = ∑ x ∈ B, (U *ᵥ w) x • sVec x := by
    intro w hw
    have hUw : U *ᵥ w = ∑ x ∈ B, (U *ᵥ w) x • Pi.single x (1 : ℂ) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hyB : y ∈ B
      · rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hxy; simp [Pi.single_eq_of_ne (Ne.symm hxy)]
        · intro h; exact (h hyB).elim
      · rw [(hmem_iff w).mp hw y hyB]
        symm; apply Finset.sum_eq_zero; intro x hxB
        simp [Pi.single_eq_of_ne (fun (h : y = x) => hyB (h ▸ hxB))]
    calc w = Uᴴ *ᵥ (U *ᵥ w) := by rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
      _ = Uᴴ *ᵥ (∑ x ∈ B, (U *ᵥ w) x • Pi.single x (1 : ℂ)) := congrArg (Uᴴ *ᵥ ·) hUw
      _ = ∑ x ∈ B, (U *ᵥ w) x • sVec x := by
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sVec]
  -- Compute `Module.finrank ℂ (fixedSpace H) = B.card` via explicit `Basis`
  let fB : B → fixedSpace H := fun x => ⟨sVec x.1, hs_mem x.1 x.2⟩
  have hfB_li : LinearIndependent ℂ fB := by
    rw [Fintype.linearIndependent_iff]
    intro a ha x
    have hval : (∑ y : B, a y • sVec y.1) = 0 := by
      have := congrArg Subtype.val ha
      simpa [fB, AddSubmonoidClass.coe_finset_sum] using this
    have hU0 := congrArg (fun z : QState n => (U *ᵥ z) x.1) hval
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hUs, Matrix.mulVec_zero, Pi.zero_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hU0
    rw [Finset.sum_eq_single x] at hU0
    · simpa using hU0
    · intro y _ hyx; simp [Pi.single_eq_of_ne (fun h => hyx (Subtype.ext h.symm))]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have hfB_span : ⊤ ≤ Submodule.span ℂ (Set.range fB) := by
    rintro ⟨w, hw⟩ _
    have hdw : (⟨w, hw⟩ : fixedSpace H) = ∑ x : B, (U *ᵥ w) x.1 • fB x := by
      apply Subtype.ext
      simpa [fB, AddSubmonoidClass.coe_finset_sum, Finset.univ_eq_attach] using
        (hdecomp w hw).trans (Finset.sum_attach B (fun x => (U *ᵥ w) x • sVec x)).symm
    rw [hdw]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  let bC : Module.Basis B ℂ (fixedSpace H) := Module.Basis.mk hfB_li hfB_span
  have hfinrank : Module.finrank ℂ (fixedSpace H) = B.card := by
    rw [Module.finrank_eq_card_basis bC, Fintype.card_coe]
  rw [hfinrank]
  -- Bound `0 ≤ lamS v ≤ ∑ x ∈ B, ‖(U *ᵥ v) x‖`
  let S_lam : Set ℝ := {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState n),
    (∀ j, IsStabilizerState (s j)) ∧ v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖}
  have hbdd : BddBelow S_lam := ⟨0, by
    rintro r ⟨m, c, s, _, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => norm_nonneg (c j)⟩
  have hlam_nonneg : 0 ≤ lamS v :=
    Real.sInf_nonneg fun r ⟨m, c, s, _, _, hr⟩ => hr ▸ Finset.sum_nonneg fun j _ => norm_nonneg (c j)
  let eB : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  have hmem_lam : (∑ x ∈ B, ‖(U *ᵥ v) x‖) ∈ S_lam := by
    refine ⟨B.card, fun j => (U *ᵥ v) (eB.symm j).1, fun j => sVec (eB.symm j).1,
      fun j => hs_stab (eB.symm j).1, ?_, ?_⟩
    · conv_lhs => rw [hdecomp v hv]
      rw [← Finset.sum_attach B (fun x => (U *ᵥ v) x • sVec x)]
      exact (Fintype.sum_equiv eB.symm _ _ (fun j => rfl)).symm
    · rw [← Finset.sum_attach B (fun x => ‖(U *ᵥ v) x‖)]
      exact (Fintype.sum_equiv eB.symm _ _ (fun j => rfl)).symm
  have hlam_le : lamS v ≤ ∑ x ∈ B, ‖(U *ᵥ v) x‖ := csInf_le hbdd hmem_lam
  have hnorm : normSq v = ∑ x ∈ B, ‖(U *ᵥ v) x‖ ^ 2 := by
    rw [← normSq_unitary_mulVec hU.1 v]
    unfold normSq
    symm; apply Finset.sum_subset (Finset.subset_univ B)
    intro x _ hxB; simp [(hmem_iff v).mp hv x hxB]
  rw [hnorm]
  calc lamS v ^ 2
      ≤ (∑ x ∈ B, ‖(U *ᵥ v) x‖) ^ 2 := pow_le_pow_left₀ hlam_nonneg hlam_le 2
    _ ≤ (B.card : ℝ) * ∑ x ∈ B, ‖(U *ᵥ v) x‖ ^ 2 := sq_sum_le_card_mul_sum_sq



private lemma zeroState_isStabilizerState (n : ℕ) : IsStabilizerState (zeroState n) :=
  ⟨1, isCliffordUnitary_one n, by rw [Matrix.one_mulVec]⟩

lemma lamS_set_nonempty {n : ℕ} (v : QState n) :
    {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState n),
      (∀ j, IsStabilizerState (s j)) ∧ v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖}.Nonempty := by
  classical
  let e : Bits n ≃ Fin (Fintype.card (Bits n)) := Fintype.equivFin (Bits n)
  refine ⟨∑ j : Fin (Fintype.card (Bits n)), ‖v (e.symm j)‖,
    Fintype.card (Bits n), fun j => v (e.symm j), fun j => Pi.single (e.symm j) (1 : ℂ),
    fun j => ⟨pauliX (e.symm j), pauliX_isClifford _, (pauliX_mulVec_zeroState _).symm⟩, ?_, rfl⟩
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (e x)]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne (fun (h : x = e.symm j) => hj (by rw [h, e.apply_symm_apply]))]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma lamS_set_bddBelow {n : ℕ} (v : QState n) :
    BddBelow {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState n),
      (∀ j, IsStabilizerState (s j)) ∧ v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖} :=
  ⟨0, by rintro r ⟨m, c, s, _, _, rfl⟩; exact Finset.sum_nonneg fun j _ => norm_nonneg (c j)⟩

lemma lamS_nonneg {n : ℕ} (v : QState n) : 0 ≤ lamS v :=
  Real.sInf_nonneg fun r ⟨m, c, s, _, _, hr⟩ => hr ▸ Finset.sum_nonneg fun j _ => norm_nonneg (c j)

lemma lamS_zero {n : ℕ} : lamS (0 : QState n) = 0 := by
  apply le_antisymm _ (lamS_nonneg 0)
  exact csInf_le (lamS_set_bddBelow 0) ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simp⟩

private lemma lamS_add_le {n : ℕ} (u v : QState n) : lamS (u + v) ≤ lamS u + lamS v := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r₁, ⟨m₁, c₁, s₁, hs₁, hu, rfl⟩, hr₁⟩ := exists_lt_of_csInf_lt (lamS_set_nonempty u) (by linarith : lamS u < lamS u + ε / 2)
  obtain ⟨r₂, ⟨m₂, c₂, s₂, hs₂, hv, rfl⟩, hr₂⟩ := exists_lt_of_csInf_lt (lamS_set_nonempty v) (by linarith : lamS v < lamS v + ε / 2)
  let c : Fin (m₁ + m₂) → ℂ := Fin.addCases c₁ c₂
  let s : Fin (m₁ + m₂) → QState n := Fin.addCases s₁ s₂
  have hmem : (∑ j : Fin (m₁ + m₂), ‖c j‖) ∈
      {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState n),
        (∀ j, IsStabilizerState (s j)) ∧ u + v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖} := by
    refine ⟨m₁ + m₂, c, s, ?_, ?_, rfl⟩
    · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa [s] using hs₁ i
      · simpa [s] using hs₂ i
    · rw [Fin.sum_univ_add, hu, hv]; simp [c, s]
  have hle : lamS (u + v) ≤ ∑ j : Fin (m₁ + m₂), ‖c j‖ := csInf_le (lamS_set_bddBelow (u + v)) hmem
  have hsum : (∑ j : Fin (m₁ + m₂), ‖c j‖) = (∑ j, ‖c₁ j‖) + (∑ j, ‖c₂ j‖) := by
    rw [Fin.sum_univ_add]; simp [c]
  linarith

private lemma lamS_smul_le {n : ℕ} (α : ℂ) (v : QState n) : lamS (α • v) ≤ ‖α‖ * lamS v := by
  by_cases hα : α = 0
  · subst hα; simp [lamS_zero]
  · have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r, ⟨m, c, s, hs, hv, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (lamS_set_nonempty v) (by
        have : 0 < ε / ‖α‖ := div_pos hε hαp
        linarith : lamS v < lamS v + ε / ‖α‖)
    have hmem : (∑ j : Fin m, ‖α * c j‖) ∈
        {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState n),
          (∀ j, IsStabilizerState (s j)) ∧ α • v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖} := by
      refine ⟨m, fun j => α * c j, s, hs, ?_, rfl⟩
      rw [hv, Finset.smul_sum]; apply Finset.sum_congr rfl; intro j _; rw [mul_smul]
    have hle : lamS (α • v) ≤ ∑ j : Fin m, ‖α * c j‖ := csInf_le (lamS_set_bddBelow (α • v)) hmem
    have hsum : (∑ j : Fin m, ‖α * c j‖) = ‖α‖ * ∑ j : Fin m, ‖c j‖ := by
      simp_rw [norm_mul, ← Finset.mul_sum]
    have hmul : ‖α‖ * (∑ j : Fin m, ‖c j‖) < ‖α‖ * (lamS v + ε / ‖α‖) :=
      mul_lt_mul_of_pos_left hr hαp
    have hsimp : ‖α‖ * (lamS v + ε / ‖α‖) = ‖α‖ * lamS v + ε := by
      field_simp [ne_of_gt hαp]
    linarith

private lemma lamS_finset_sum_le {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → QState n) :
    lamS (∑ i ∈ S, f i) ≤ ∑ i ∈ S, lamS (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lamS_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lamS_add_le _ _).trans (add_le_add (le_refl _) ih)

lemma normSq_nonneg {n : ℕ} (v : QState n) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _


/-! ## Lemma 3.2 (Code merging; arXiv:2610.06819v1, p. 11) -/

private lemma signedPauli_herm {n : ℕ} {g : Op n} (hg : IsSignedPauli g) : gᴴ = g := by
  rcases hg with ⟨p, rfl | rfl⟩
  · exact pauliW_conjTranspose p
  · rw [Matrix.conjTranspose_neg, pauliW_conjTranspose]

private lemma signedPauli_mul_self {n : ℕ} {g : Op n} (hg : IsSignedPauli g) : g * g = 1 := by
  rcases hg with ⟨p, rfl | rfl⟩
  · exact pauliW_mul_self p
  · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, pauliW_mul_self]

private lemma signedPauli_comm_or_anticomm {n : ℕ} {g h : Op n}
    (hg : IsSignedPauli g) (hh : IsSignedPauli h) :
    g * h = h * g ∨ g * h = -(h * g) := by
  have hW : ∀ p q : PBar n, pauliW p * pauliW q = pauliW q * pauliW p ∨
      pauliW p * pauliW q = -(pauliW q * pauliW p) := by
    intro p q
    obtain ⟨c, hc⟩ := pauliW_mul_exists p q
    have hconj : pauliW q * pauliW p = conj (Complex.I ^ c.val) • pauliW (p + q) := by
      have h1 : (pauliW p * pauliW q)ᴴ = (Complex.I ^ c.val • pauliW (p + q))ᴴ :=
        congrArg Matrix.conjTranspose hc
      rw [Matrix.conjTranspose_mul, pauliW_conjTranspose, pauliW_conjTranspose,
        Matrix.conjTranspose_smul, pauliW_conjTranspose] at h1
      simpa [Complex.star_def] using h1
    fin_cases c
    · left; rw [hc, hconj]; simp
    · right; rw [hc, hconj]; simp
    · left; rw [hc, hconj]; simp
    · right; rw [hc, hconj]
      change Complex.I ^ 3 • pauliW (p + q) = -(conj (Complex.I ^ 3) • pauliW (p + q))
      have hI3 : conj (Complex.I ^ 3) = -(Complex.I ^ 3) := by
        rw [map_pow, Complex.conj_I]; ring
      rw [hI3, neg_smul, neg_neg]
  rcases hg with ⟨p, rfl | rfl⟩ <;> rcases hh with ⟨q, rfl | rfl⟩
  · exact hW p q
  · rcases hW p q with h1 | h1
    · left; simp [h1]
    · right; simp [h1]
  · rcases hW p q with h1 | h1
    · left; simp [h1]
    · right; simp [h1]
  · rcases hW p q with h1 | h1
    · left; simp [h1]
    · right; simp [h1]

private lemma isSignedPauliGroup_finite {n : ℕ} {H : Set (Op n)} (hH : IsSignedPauliGroup H) :
    H.Finite := by
  have hsub : H ⊆ Set.range (@pauliW n) ∪ Set.range (fun p : PBar n => -pauliW p) := by
    intro g hg
    rcases hH.2.2.1 g hg with ⟨p, rfl | rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
  exact ((Set.finite_range _).union (Set.finite_range _)).subset hsub

private lemma pauliW_ne_neg_self {n : ℕ} (p : PBar n) : pauliW p ≠ -pauliW p := by
  intro h
  have h1 : pauliW p * pauliW p = pauliW p * (-pauliW p) := congrArg (pauliW p * ·) h
  rw [pauliW_mul_self, Matrix.mul_neg, pauliW_mul_self] at h1
  have h00 := congrArg (fun M : Op n => M (fun _ => false) (fun _ => false)) h1
  simp at h00
  norm_num at h00

set_option maxHeartbeats 600000 in
private lemma finrank_mul_card_eq_two_pow {n : ℕ} (H : Set (Op n)) (hH : IsSignedPauliGroup H) :
    Module.finrank ℂ (fixedSpace H) * (isSignedPauliGroup_finite hH).toFinset.card = 2 ^ n := by
  classical
  have ⟨h1H, hmulH, hspH, hcommH, hneg1H⟩ := hH
  -- Subspace `P ⊆ PBar n` of Pauli classes appearing in `H`
  let P : Submodule (ZMod 2) (PBar n) :=
    { carrier := {p | ∃ g ∈ H, g = pauliW p ∨ g = -pauliW p}
      zero_mem' := ⟨1, h1H, Or.inl pauliW_zero_eq_one.symm⟩
      add_mem' := by
        rintro p₁ p₂ ⟨g₁, hg₁H, hg₁⟩ ⟨g₂, hg₂H, hg₂⟩
        refine ⟨g₁ * g₂, hmulH g₁ hg₁H g₂ hg₂H, ?_⟩
        obtain ⟨q, hq⟩ := hspH (g₁ * g₂) (hmulH g₁ hg₁H g₂ hg₂H)
        obtain ⟨c, hc⟩ := pauliW_mul_exists p₁ p₂
        have hq_eq : q = p₁ + p₂ := by
          have hmul_c : ∃ d : Fin 4, g₁ * g₂ = Complex.I ^ d.val • pauliW (p₁ + p₂) := by
            rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
            · exact ⟨c, hc⟩
            · exact ⟨⟨(c.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, by
                rw [Matrix.mul_neg, hc, ← neg_smul, ← I_pow_mod_four, pow_add, Complex.I_sq]; ring_nf⟩
            · exact ⟨⟨(c.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, by
                rw [Matrix.neg_mul, hc, ← neg_smul, ← I_pow_mod_four, pow_add, Complex.I_sq]; ring_nf⟩
            · exact ⟨c, by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hc]⟩
          obtain ⟨d, hd⟩ := hmul_c
          rcases hq with hpos | hneg
          · exact pauliW_eq_smul_iff 0 d q (p₁ + p₂) (by simpa [hpos] using hd)
          · exact pauliW_eq_smul_iff 2 d q (p₁ + p₂) (by
              have : Complex.I ^ (2 : Fin 4).val • pauliW q = -pauliW q := by
                show Complex.I ^ 2 • pauliW q = -pauliW q; rw [Complex.I_sq, neg_one_smul]
              rw [this, ← hneg, hd])
        rwa [hq_eq] at hq
      smul_mem' := by
        rintro c p ⟨g, hgH, hg⟩
        rcases zmod2_eq_0_or_1 c with rfl | rfl
        · simpa using (⟨1, h1H, Or.inl pauliW_zero_eq_one.symm⟩ : ∃ g ∈ H, g = pauliW 0 ∨ g = -pauliW 0)
        · simpa using (⟨g, hgH, hg⟩ : ∃ g ∈ H, g = pauliW p ∨ g = -pauliW p) }
  let k : ℕ := Module.finrank (ZMod 2) P
  let b : Module.Basis (Fin k) (ZMod 2) P := Module.finBasis (ZMod 2) P
  let p : Fin k → PBar n := fun i => (b i).1
  have hlin : LinearIndependent (ZMod 2) p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hP0 : (∑ i : Fin k, c i • b i) = 0 := by
      apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]; exact hc
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c hP0
  let g : Fin k → Op n := fun i => Classical.choose (b i).2
  have hgH : ∀ i, g i ∈ H := fun i => (Classical.choose_spec (b i).2).1
  have hgp : ∀ i, g i = pauliW (p i) ∨ g i = -pauliW (p i) := fun i => (Classical.choose_spec (b i).2).2
  obtain ⟨U, hU, σ, hσ, hUg⟩ := (lemma_2_4 n).2.2 H ⟨h1H, hmulH, hspH, hcommH, hneg1H⟩ k g p hgH hgp hlin
  have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hU2 : U * Uᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU.1
  -- Key: `w ∈ fixedSpace H ↔ ∀ i, g i *ᵥ w = w`
  have hfix_gens : ∀ w : QState n, w ∈ fixedSpace H ↔ ∀ i : Fin k, g i *ᵥ w = w := by
    intro w
    rw [mem_fixedSpace_iff]
    refine ⟨fun hw i => hw (g i) (hgH i), fun hgw h hhH => ?_⟩
    obtain ⟨q, hq⟩ := hspH h hhH
    have hqP : q ∈ P := ⟨h, hhH, hq⟩
    let c : Fin k → ZMod 2 := b.repr ⟨q, hqP⟩
    have hsum_q : (∑ i : Fin k, c i • p i) = q := by
      have hrepr := b.sum_repr ⟨q, hqP⟩
      have hval := congrArg Subtype.val hrepr
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      exact hval
    -- Build ordered product via `Finset.induction_on` (commutative in `H`!)
    have hprod_aux : ∀ A : Finset (Fin k),
        ∃ hA : Op n, hA ∈ H ∧ (∃ d : Fin 4, hA = Complex.I ^ d.val • pauliW (∑ i ∈ A, c i • p i)) ∧
          hA *ᵥ w = w := by
      intro A; induction A using Finset.induction_on with
      | empty =>
        exact ⟨1, h1H, ⟨0, by simp [pauliW_zero_eq_one]⟩, Matrix.one_mulVec w⟩
      | insert a A ha ihA =>
        obtain ⟨hA, hAH, ⟨dA, hdA⟩, hAw⟩ := ihA
        rw [Finset.sum_insert ha]
        rcases zmod2_eq_0_or_1 (c a) with hc0 | hc1
        · exact ⟨hA, hAH, ⟨dA, by simpa [hc0] using hdA⟩, hAw⟩
        · refine ⟨g a * hA, hmulH (g a) (hgH a) hA hAH, ?_, by rw [← Matrix.mulVec_mulVec, hAw, hgw a]⟩
          obtain ⟨e, he⟩ := pauliW_mul_exists (p a) (∑ i ∈ A, c i • p i)
          rcases hgp a with hga | hga
          · refine ⟨⟨(dA.val + e.val) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
            rw [hga, hdA, Matrix.mul_smul, he, smul_smul, ← pow_add, I_pow_mod_four, hc1, one_smul]
          · refine ⟨⟨(dA.val + e.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
            rw [hga, hdA, Matrix.neg_mul, Matrix.mul_smul, he, smul_smul, ← neg_smul, hc1, one_smul]
            congr 1; rw [← I_pow_mod_four, pow_add, pow_add, Complex.I_sq]; ring
    obtain ⟨h', hh'H, ⟨d', hd'⟩, hh'w⟩ := hprod_aux Finset.univ
    rw [hsum_q] at hd'
    obtain ⟨q', hq'⟩ := hspH h' hh'H
    have hq'_eq : q' = q := by
      rcases hq' with hpos | hneg
      · exact pauliW_eq_smul_iff 0 d' q' q (by simpa [hpos] using hd')
      · exact pauliW_eq_smul_iff 2 d' q' q (by
          have : Complex.I ^ (2 : Fin 4).val • pauliW q' = -pauliW q' := by
            show Complex.I ^ 2 • pauliW q' = -pauliW q'; rw [Complex.I_sq, neg_one_smul]
          rw [this, ← hneg, hd'])
    rw [hq'_eq] at hq'
    have hh_eq : h = h' := by
      rcases hq with h1 | h1 <;> rcases hq' with h2 | h2
      · rw [h1, h2]
      · exfalso; apply hneg1H
        have hmul : h * h' = -1 := by rw [h1, h2, Matrix.mul_neg, pauliW_mul_self]
        rw [← hmul]; exact hmulH h hhH h' hh'H
      · exfalso; apply hneg1H
        have hmul : h * h' = -1 := by rw [h1, h2, Matrix.neg_mul, pauliW_mul_self]
        rw [← hmul]; exact hmulH h hhH h' hh'H
      · rw [h1, h2]
    rwa [hh_eq]
  -- Support set `B = {x : Bits n | ∀ i, x (σ i) = false}`
  let B : Finset (Bits n) := Finset.univ.filter fun x => ∀ i : Fin k, x (σ i) = false
  have hmem_iff : ∀ w : QState n, w ∈ fixedSpace H ↔ ∀ x : Bits n, x ∉ B → (U *ᵥ w) x = 0 := by
    intro w
    rw [hfix_gens]
    have hgi : ∀ i : Fin k, g i *ᵥ w = w ↔ pauliW (zSingle (σ i)) *ᵥ (U *ᵥ w) = U *ᵥ w := by
      intro i; constructor
      · intro h
        have h1 : (U * g i * Uᴴ) *ᵥ (U *ᵥ w) = U *ᵥ w := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU1, Matrix.mul_one,
            ← Matrix.mulVec_mulVec, h]
        rwa [hUg i] at h1
      · intro h
        rw [← hUg i] at h
        have h1 := congrArg (fun z : QState n => Uᴴ *ᵥ z) h
        have hL : Uᴴ *ᵥ ((U * g i * Uᴴ) *ᵥ (U *ᵥ w)) = g i *ᵥ w := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have hmat : Uᴴ * (U * g i * Uᴴ * U) = g i := by
            calc Uᴴ * (U * g i * Uᴴ * U)
                = Uᴴ * (U * g i * (Uᴴ * U)) := by rw [Matrix.mul_assoc (U * g i)]
              _ = Uᴴ * (U * g i) := by rw [hU1, Matrix.mul_one]
              _ = (Uᴴ * U) * g i := by rw [Matrix.mul_assoc]
              _ = g i := by rw [hU1, Matrix.one_mul]
          rw [Matrix.mul_assoc Uᴴ, hmat]
        have hR : Uᴴ *ᵥ (U *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
        rw [hL, hR] at h1; exact h1
    simp_rw [hgi]
    constructor
    · intro h x hxB
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hxB
      obtain ⟨i, hi⟩ := hxB
      have hxt : x (σ i) = true := by cases h' : x (σ i) <;> simp_all
      have hev := congrFun (h i) x
      rw [pauliW_zSingle_mulVec, if_pos hxt, neg_one_mul] at hev
      have h2 : (2 : ℂ) * (U *ᵥ w) x = 0 := by linear_combination -hev
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · intro h i; ext x
      rw [pauliW_zSingle_mulVec]
      cases hxi : x (σ i)
      · simp
      · have hxB : x ∉ B := by simp [B]; exact ⟨i, by simp [hxi]⟩
        simp [h x hxB]
  -- Stabilizer basis `{Uᴴ *ᵥ e_x : x ∈ B}` of `fixedSpace H`
  let sVec : Bits n → QState n := fun x => Uᴴ *ᵥ Pi.single x (1 : ℂ)
  have hs_stab : ∀ x : Bits n, IsStabilizerState (sVec x) := by
    intro x
    refine ⟨Uᴴ * pauliX x, ?_, ?_⟩
    · have hUc : IsCliffordUnitary Uᴴ := by
        rw [← Matrix.star_eq_conjTranspose]; exact isCliffordUnitary_star hU
      exact isCliffordUnitary_mul hUc (pauliX_isClifford x)
    · simp only [sVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_zeroState]
  have hUs : ∀ x : Bits n, U *ᵥ sVec x = Pi.single x (1 : ℂ) := by
    intro x; simp only [sVec, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  have hs_mem : ∀ x ∈ B, sVec x ∈ fixedSpace H := by
    intro x hxB; rw [hmem_iff]; intro y hyB
    rw [hUs, Pi.single_eq_of_ne (fun (h : y = x) => hyB (h ▸ hxB))]
  have hdecomp : ∀ w : QState n, w ∈ fixedSpace H → w = ∑ x ∈ B, (U *ᵥ w) x • sVec x := by
    intro w hw
    have hUw : U *ᵥ w = ∑ x ∈ B, (U *ᵥ w) x • Pi.single x (1 : ℂ) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hyB : y ∈ B
      · rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hxy; simp [Pi.single_eq_of_ne (Ne.symm hxy)]
        · intro h; exact (h hyB).elim
      · rw [(hmem_iff w).mp hw y hyB]
        symm; apply Finset.sum_eq_zero; intro x hxB
        simp [Pi.single_eq_of_ne (fun (h : y = x) => hyB (h ▸ hxB))]
    calc w = Uᴴ *ᵥ (U *ᵥ w) := by rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
      _ = Uᴴ *ᵥ (∑ x ∈ B, (U *ᵥ w) x • Pi.single x (1 : ℂ)) := congrArg (Uᴴ *ᵥ ·) hUw
      _ = ∑ x ∈ B, (U *ᵥ w) x • sVec x := by
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sVec]
  -- Compute `Module.finrank ℂ (fixedSpace H) = B.card` via explicit `Basis`
  let fB : B → fixedSpace H := fun x => ⟨sVec x.1, hs_mem x.1 x.2⟩
  have hfB_li : LinearIndependent ℂ fB := by
    rw [Fintype.linearIndependent_iff]
    intro a ha x
    have hval : (∑ y : B, a y • sVec y.1) = 0 := by
      have := congrArg Subtype.val ha
      simpa [fB, AddSubmonoidClass.coe_finset_sum] using this
    have hU0 := congrArg (fun z : QState n => (U *ᵥ z) x.1) hval
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hUs, Matrix.mulVec_zero, Pi.zero_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hU0
    rw [Finset.sum_eq_single x] at hU0
    · simpa using hU0
    · intro y _ hyx; simp [Pi.single_eq_of_ne (fun h => hyx (Subtype.ext h.symm))]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have hfB_span : ⊤ ≤ Submodule.span ℂ (Set.range fB) := by
    rintro ⟨w, hw⟩ _
    have hdw : (⟨w, hw⟩ : fixedSpace H) = ∑ x : B, (U *ᵥ w) x.1 • fB x := by
      apply Subtype.ext
      simpa [fB, AddSubmonoidClass.coe_finset_sum, Finset.univ_eq_attach] using
        (hdecomp w hw).trans (Finset.sum_attach B (fun x => (U *ᵥ w) x • sVec x)).symm
    rw [hdw]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  let bC : Module.Basis B ℂ (fixedSpace H) := Module.Basis.mk hfB_li hfB_span
  have hfinrank : Module.finrank ℂ (fixedSpace H) = B.card := by
    rw [Module.finrank_eq_card_basis bC, Fintype.card_coe]
  -- Now compute `B.card = 2 ^ (n - k)` and `Hf.card = 2 ^ k`!
  let S_img : Finset (Fin n) := Finset.univ.image σ
  have hS_card : S_img.card = k := by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_fin]
  have hk_le_n : k ≤ n := by
    have := Finset.card_le_univ S_img
    rw [hS_card, Fintype.card_fin] at this
    exact this
  let Comp : Type := {j : Fin n // j ∉ S_img}
  have hComp_card : Fintype.card Comp = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS_card]
  have hB_card : B.card = 2 ^ (n - k) := by
    let eBC : {x : Bits n // x ∈ B} ≃ (Comp → Bool) :=
      { toFun := fun x j => x.1 j.1
        invFun := fun f =>
          ⟨fun j => if hj : j ∈ S_img then false else f ⟨j, hj⟩, by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            intro i
            have hi : σ i ∈ S_img := Finset.mem_image_of_mem σ (Finset.mem_univ i)
            simp [hi]⟩
        left_inv := by
          rintro ⟨x, hx⟩
          apply Subtype.ext; ext j
          by_cases hj : j ∈ S_img
          · simp only [hj, ↓reduceDIte]
            simp only [S_img, Finset.mem_image, Finset.mem_univ, true_and] at hj
            rcases hj with ⟨i, rfl⟩
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact (hx i).symm
          · simp [hj]
        right_inv := by
          intro f; ext ⟨j, hj⟩; simp [hj] }
    have hc := Fintype.card_congr eBC
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, hComp_card] at hc
    exact hc
  -- Show `(isSignedPauliGroup_finite hH).toFinset.card = 2 ^ k` via bijection with `P`!
  let Hf := (isSignedPauliGroup_finite hH).toFinset
  have hP_card : Fintype.card P = 2 ^ k := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := P)
    simpa [k, ZMod.card] using h1
  have hHf_card : Hf.card = 2 ^ k := by
    -- Bijection `P ≃ {g : Op n // g ∈ Hf}`: each `p ∈ P` has a UNIQUE `g ∈ H` in class `p`!
    have huniq : ∀ (p : PBar n) (g₁ g₂ : Op n), g₁ ∈ H → g₂ ∈ H →
        (g₁ = pauliW p ∨ g₁ = -pauliW p) → (g₂ = pauliW p ∨ g₂ = -pauliW p) → g₁ = g₂ := by
      intro p g₁ g₂ hg₁H hg₂H hg₁ hg₂
      rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
      · rfl
      · exfalso; apply hneg1H
        have hmul := hmulH (pauliW p) hg₁H (-pauliW p) hg₂H
        rwa [Matrix.mul_neg, pauliW_mul_self] at hmul
      · exfalso; apply hneg1H
        have hmul := hmulH (-pauliW p) hg₁H (pauliW p) hg₂H
        rwa [Matrix.neg_mul, pauliW_mul_self] at hmul
      · rfl
    have hclass_uniq : ∀ (g : Op n) (p₁ p₂ : PBar n),
        (g = pauliW p₁ ∨ g = -pauliW p₁) → (g = pauliW p₂ ∨ g = -pauliW p₂) → p₁ = p₂ := by
      intro g p₁ p₂ h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact pauliW_eq_smul_iff 0 0 p₁ p₂ (by simpa using h)
      · exact pauliW_eq_smul_iff 0 2 p₁ p₂ (by
          show (Complex.I ^ 0 : ℂ) • pauliW p₁ = Complex.I ^ 2 • pauliW p₂
          rw [pow_zero, one_smul, Complex.I_sq, neg_one_smul]; exact h)
      · exact pauliW_eq_smul_iff 2 0 p₁ p₂ (by
          show (Complex.I ^ 2 : ℂ) • pauliW p₁ = Complex.I ^ 0 • pauliW p₂
          rw [pow_zero, one_smul, Complex.I_sq, neg_one_smul]; exact h)
      · exact pauliW_eq_smul_iff 2 2 p₁ p₂ (by
          show (Complex.I ^ 2 : ℂ) • pauliW p₁ = Complex.I ^ 2 • pauliW p₂
          rw [Complex.I_sq, neg_one_smul, neg_one_smul]; exact h)
    let ePH : P ≃ {g : Op n // g ∈ Hf} :=
      { toFun := fun q => ⟨Classical.choose q.2,
          (Set.Finite.mem_toFinset _).mpr (Classical.choose_spec q.2).1⟩
        invFun := fun g =>
          let hgH : g.1 ∈ H := (Set.Finite.mem_toFinset _).mp g.2
          ⟨Classical.choose (hspH g.1 hgH), ⟨g.1, hgH, Classical.choose_spec (hspH g.1 hgH)⟩⟩
        left_inv := by
          rintro ⟨q, hq⟩
          apply Subtype.ext
          set g₀ := Classical.choose hq
          have hg₀H : g₀ ∈ H := (Classical.choose_spec hq).1
          have hg₀q : g₀ = pauliW q ∨ g₀ = -pauliW q := (Classical.choose_spec hq).2
          exact hclass_uniq g₀ _ q (Classical.choose_spec (hspH g₀ hg₀H)) hg₀q
        right_inv := by
          rintro ⟨g₀, hg₀⟩
          apply Subtype.ext
          have hg₀H : g₀ ∈ H := (Set.Finite.mem_toFinset _).mp hg₀
          set q := Classical.choose (hspH g₀ hg₀H)
          have hq : g₀ = pauliW q ∨ g₀ = -pauliW q := Classical.choose_spec (hspH g₀ hg₀H)
          have hmem : q ∈ P := ⟨g₀, hg₀H, hq⟩
          exact huniq q _ g₀ (Classical.choose_spec hmem).1 hg₀H (Classical.choose_spec hmem).2 hq }
    have hc := Fintype.card_congr ePH
    rw [Fintype.card_coe, hP_card] at hc
    exact hc.symm
  change Module.finrank ℂ (fixedSpace H) * Hf.card = 2 ^ n
  rw [hfinrank, hB_card, hHf_card, ← pow_add, Nat.sub_add_cancel hk_le_n]

private noncomputable def codeProj {n : ℕ} (H : Set (Op n)) (hH : IsSignedPauliGroup H) : Op n :=
  let Hf := (isSignedPauliGroup_finite hH).toFinset
  ((Hf.card : ℂ)⁻¹) • ∑ g ∈ Hf, g

private lemma codeProj_mul_mem {n : ℕ} {H : Set (Op n)} (hH : IsSignedPauliGroup H)
    {h : Op n} (hh : h ∈ H) :
    h * codeProj H hH = codeProj H hH ∧ codeProj H hH * h = codeProj H hH := by
  let Hf := (isSignedPauliGroup_finite hH).toFinset
  have hsumL : h * ∑ g ∈ Hf, g = ∑ g ∈ Hf, g := by
    rw [Matrix.mul_sum]
    refine Finset.sum_bij (fun g _ => h * g) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Set.Finite.mem_toFinset] at hg ⊢
      exact hH.2.1 h hh g hg
    · intro g₁ hg₁ g₂ hg₂ heq
      have hsq := signedPauli_mul_self (hH.2.2.1 h hh)
      have := congrArg (h * ·) heq
      simpa [← Matrix.mul_assoc, hsq] using this
    · intro g hg
      refine ⟨h * g, ?_, ?_⟩
      · rw [Set.Finite.mem_toFinset] at hg ⊢
        exact hH.2.1 h hh g hg
      · rw [← Matrix.mul_assoc, signedPauli_mul_self (hH.2.2.1 h hh), Matrix.one_mul]
    · intro g _; rfl
  have hcomm_sum : h * ∑ g ∈ Hf, g = (∑ g ∈ Hf, g) * h := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g hg => ?_
    exact hH.2.2.2.1 h hh g ((Set.Finite.mem_toFinset _).mp hg)
  constructor
  · unfold codeProj; rw [Matrix.mul_smul, hsumL]
  · unfold codeProj; rw [Matrix.smul_mul, ← hcomm_sum, hsumL]

private lemma codeProj_isOrthProj {n : ℕ} (H : Set (Op n)) (hH : IsSignedPauliGroup H) :
    IsOrthProj (codeProj H hH) (fixedSpace H) := by
  let Hf := (isSignedPauliGroup_finite hH).toFinset
  have hcard_pos : 0 < Hf.card := Finset.card_pos.mpr ⟨1, (Set.Finite.mem_toFinset _).mpr hH.1⟩
  have hcard_ne : (Hf.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
  refine ⟨?_, ?_, ?_⟩
  · -- P * P = P
    calc codeProj H hH * codeProj H hH
        = ((Hf.card : ℂ)⁻¹) • ((∑ g ∈ Hf, g) * codeProj H hH) := by
            unfold codeProj; rw [Matrix.smul_mul]
      _ = ((Hf.card : ℂ)⁻¹) • (∑ g ∈ Hf, (g * codeProj H hH)) := by rw [Matrix.sum_mul]
      _ = ((Hf.card : ℂ)⁻¹) • (∑ _g ∈ Hf, codeProj H hH) := by
            congr 1; exact Finset.sum_congr rfl fun g hg =>
              (codeProj_mul_mem hH ((Set.Finite.mem_toFinset _).mp hg)).1
      _ = ((Hf.card : ℂ)⁻¹) • ((Hf.card : ℂ) • codeProj H hH) := by
            rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
      _ = codeProj H hH := by rw [smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  · -- Pᴴ = P
    unfold codeProj
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hinv : star ((Hf.card : ℂ)⁻¹) = (Hf.card : ℂ)⁻¹ := by simp
    rw [hinv]
    congr 1
    exact Finset.sum_congr rfl fun g hg =>
      signedPauli_herm (hH.2.2.1 g ((Set.Finite.mem_toFinset _).mp hg))
  · -- v ∈ fixedSpace H ↔ P *ᵥ v = v
    intro v
    rw [mem_fixedSpace_iff]
    constructor
    · intro hv
      unfold codeProj
      rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
      have hs : ∑ g ∈ Hf, g *ᵥ v = ∑ _g ∈ Hf, v :=
        Finset.sum_congr rfl fun g hg => hv g ((Set.Finite.mem_toFinset _).mp hg)
      rw [hs, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
    · intro hp g hg
      calc g *ᵥ v = g *ᵥ (codeProj H hH *ᵥ v) := by rw [hp]
        _ = (g * codeProj H hH) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = codeProj H hH *ᵥ v := by rw [(codeProj_mul_mem hH hg).1]
        _ = v := hp

private lemma isOrthProj_unique {n : ℕ} {P Q : Op n} {V : Submodule ℂ (QState n)}
    (hP : IsOrthProj P V) (hQ : IsOrthProj Q V) : P = Q := by
  have hPQ : P * Q = Q := by
    apply Matrix.ext_of_mulVec_single
    intro x
    have hQxV : Q *ᵥ Pi.single x (1 : ℂ) ∈ V := by
      rw [hQ.2.2, Matrix.mulVec_mulVec, hQ.1]
    rw [← Matrix.mulVec_mulVec, (hP.2.2 _).mp hQxV]
  have hQP : Q * P = P := by
    apply Matrix.ext_of_mulVec_single
    intro x
    have hPxV : P *ᵥ Pi.single x (1 : ℂ) ∈ V := by
      rw [hP.2.2, Matrix.mulVec_mulVec, hP.1]
    rw [← Matrix.mulVec_mulVec, (hQ.2.2 _).mp hPxV]
  have hPQ' : Q * P = Q := by
    have := congrArg Matrix.conjTranspose hPQ
    rwa [Matrix.conjTranspose_mul, hP.2.1, hQ.2.1] at this
  exact hQP.symm.trans hPQ'

private lemma inner_mulVec_left {n : ℕ} (A : Op n) (v w : QState n) :
    inner (A *ᵥ v) w = inner v (Aᴴ *ᵥ w) := by
  unfold inner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma inner_smul_right {n : ℕ} (α : ℂ) (v w : QState n) :
    inner v (α • w) = α * inner v w := by
  unfold inner
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma normSq_eq_inner_re {n : ℕ} (v : QState n) :
    normSq v = (inner v v).re := by
  unfold normSq inner
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma normSq_nonneg' {n : ℕ} (v : QState n) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma normSq_proj_eq_and_le {n : ℕ} {Q : Op n} (hQ2 : Q * Q = Q) (hQH : Qᴴ = Q) (v : QState n) :
    normSq (Q *ᵥ v) = (inner v (Q *ᵥ v)).re ∧ normSq (Q *ᵥ v) ≤ normSq v := by
  have heq : normSq (Q *ᵥ v) = (inner v (Q *ᵥ v)).re := by
    rw [normSq_eq_inner_re, inner_mulVec_left, hQH, Matrix.mulVec_mulVec, hQ2]
  have hle : normSq (Q *ᵥ v) ≤ normSq v := by
    have hdiff : normSq (v - Q *ᵥ v) = normSq v - normSq (Q *ᵥ v) := by
      rw [normSq_eq_inner_re, normSq_eq_inner_re, heq]
      have hexp : inner (v - Q *ᵥ v) (v - Q *ᵥ v) = inner v v - inner v (Q *ᵥ v) - inner (Q *ᵥ v) v + inner (Q *ᵥ v) (Q *ᵥ v) := by
        unfold inner
        simp only [Pi.sub_apply, map_sub]
        have : ∀ x : Bits n, (conj (v x) - conj ((Q *ᵥ v) x)) * (v x - (Q *ᵥ v) x) =
            conj (v x) * v x - conj (v x) * (Q *ᵥ v) x - conj ((Q *ᵥ v) x) * v x + conj ((Q *ᵥ v) x) * (Q *ᵥ v) x :=
          fun x => by ring
        simp_rw [this]
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hqq : inner (Q *ᵥ v) (Q *ᵥ v) = inner v (Q *ᵥ v) := by
        rw [inner_mulVec_left, hQH, Matrix.mulVec_mulVec, hQ2]
      have hqv : inner (Q *ᵥ v) v = inner v (Q *ᵥ v) := by
        rw [inner_mulVec_left, hQH]
      rw [hexp, hqq, hqv]
      have : inner v v - inner v (Q *ᵥ v) - inner v (Q *ᵥ v) + inner v (Q *ᵥ v) = inner v v - inner v (Q *ᵥ v) := by ring
      rw [this, Complex.sub_re]
    linarith [normSq_nonneg' (v - Q *ᵥ v)]
  exact ⟨heq, hle⟩

private lemma opNorm_nonneg {n : ℕ} (A : Op n) : 0 ≤ opNorm A := by
  unfold opNorm
  have hmem : (0 : ℝ) ∈ (fun v => vnorm (A *ᵥ v)) '' {v : QState n | vnorm v ≤ 1} := by
    refine ⟨0, ?_, ?_⟩
    · simp [vnorm, normSq]
    · simp [vnorm, normSq]
  have hbdd : BddAbove ((fun v => vnorm (A *ᵥ v)) '' {v : QState n | vnorm v ≤ 1}) := by
    refine ⟨Real.sqrt (frobSq A), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    apply Real.sqrt_le_sqrt
    unfold normSq frobSq
    have hrow : ∀ x : Bits n, ‖(A *ᵥ v) x‖ ^ 2 ≤ (∑ y, ‖A x y‖ ^ 2) * normSq v := by
      intro x
      calc ‖(A *ᵥ v) x‖ ^ 2 = ‖∑ y, A x y * v y‖ ^ 2 := rfl
        _ ≤ (∑ y, ‖A x y * v y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ y, ‖A x y‖ * ‖v y‖) ^ 2 := by simp_rw [norm_mul]
        _ ≤ (∑ y, ‖A x y‖ ^ 2) * (∑ y, ‖v y‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ y, ‖A x y‖ ^ 2) * normSq v := rfl
    have hv1 : normSq v ≤ 1 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
      rwa [Real.sq_sqrt (normSq_nonneg' v), one_pow] at hsq
    calc ∑ x, ‖(A *ᵥ v) x‖ ^ 2
        ≤ ∑ x, (∑ y, ‖A x y‖ ^ 2) * normSq v := Finset.sum_le_sum fun x _ => hrow x
      _ = (∑ x, ∑ y, ‖A x y‖ ^ 2) * normSq v := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ x, ∑ y, ‖A x y‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hv1 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ x, ∑ y, ‖A x y‖ ^ 2 := mul_one _
  exact le_csSup hbdd hmem

theorem lemma_3_2 {n : ℕ} (C₁ C₂ : Submodule ℂ (QState n)) (hC₁ : IsStabilizerCode C₁)
    (hC₂ : IsStabilizerCode C₂) (P₁ P₂ : Op n) (hP₁ : IsOrthProj P₁ C₁) (hP₂ : IsOrthProj P₂ C₂)
    (η : ℝ) (hη : opNorm (P₁ * P₂) = η) (hηpos : 0 < η) :
    ∃ C : Submodule ℂ (QState n), IsStabilizerCode C ∧ C₁ ≤ C ∧ C₂ ≤ C ∧
      (Module.finrank ℂ C : ℝ) ≤
        (Module.finrank ℂ C₁ : ℝ) * (Module.finrank ℂ C₂ : ℝ) / η ^ 2 := by
  classical
  obtain ⟨H₁, hH₁, rfl⟩ := hC₁
  obtain ⟨H₂, hH₂, rfl⟩ := hC₂
  have hP1_eq : P₁ = codeProj H₁ hH₁ := isOrthProj_unique hP₁ (codeProj_isOrthProj H₁ hH₁)
  have hP2_eq : P₂ = codeProj H₂ hH₂ := isOrthProj_unique hP₂ (codeProj_isOrthProj H₂ hH₂)
  -- Centralizer of `H₂` inside `H₁`
  let Hc : Set (Op n) := {g ∈ H₁ | ∀ h ∈ H₂, g * h = h * g}
  have hHc : IsSignedPauliGroup Hc := by
    refine ⟨⟨hH₁.1, fun h _ => by simp⟩, ?_, ?_, ?_, ?_⟩
    · rintro g₁ ⟨hg₁, hc₁⟩ g₂ ⟨hg₂, hc₂⟩
      refine ⟨hH₁.2.1 g₁ hg₁ g₂ hg₂, fun h hh => ?_⟩
      rw [Matrix.mul_assoc, hc₂ h hh, ← Matrix.mul_assoc, hc₁ h hh, Matrix.mul_assoc]
    · rintro g ⟨hg, _⟩; exact hH₁.2.2.1 g hg
    · rintro g₁ ⟨hg₁, _⟩ g₂ ⟨hg₂, _⟩; exact hH₁.2.2.2.1 g₁ hg₁ g₂ hg₂
    · rintro ⟨hneg, _⟩; exact hH₁.2.2.2.2 hneg
  let Hf₁ := (isSignedPauliGroup_finite hH₁).toFinset
  let Hf₂ := (isSignedPauliGroup_finite hH₂).toFinset
  let Hfc := (isSignedPauliGroup_finite hHc).toFinset
  have hHfc_sub : Hfc ⊆ Hf₁ := fun g hg => by
    rw [Set.Finite.mem_toFinset] at hg ⊢; exact hg.1
  -- Key identity: `P₂ * P₁ * P₂ = (|Hc| / |H₁|) • (codeProj Hc * P₂)`
  let Q : Op n := codeProj Hc hHc * P₂
  have hQ_comm : codeProj Hc hHc * P₂ = P₂ * codeProj Hc hHc := by
    have hsum : (∑ g ∈ Hfc, g) * (∑ h ∈ Hf₂, h) = (∑ h ∈ Hf₂, h) * (∑ g ∈ Hfc, g) := by
      rw [Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun h hh => ?_
      exact ((Set.Finite.mem_toFinset _).mp hg).2 h ((Set.Finite.mem_toFinset _).mp hh)
    rw [hP2_eq]; unfold codeProj
    change ((Hfc.card : ℂ)⁻¹ • ∑ g ∈ Hfc, g) * ((Hf₂.card : ℂ)⁻¹ • ∑ h ∈ Hf₂, h) =
      ((Hf₂.card : ℂ)⁻¹ • ∑ h ∈ Hf₂, h) * ((Hfc.card : ℂ)⁻¹ • ∑ g ∈ Hfc, g)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hsum, smul_comm]
  have hQ_proj : Q * Q = Q ∧ Qᴴ = Q := by
    have hPc := codeProj_isOrthProj Hc hHc
    refine ⟨?_, ?_⟩
    · calc Q * Q = codeProj Hc hHc * (P₂ * codeProj Hc hHc) * P₂ := by simp [Q, Matrix.mul_assoc]
        _ = codeProj Hc hHc * (codeProj Hc hHc * P₂) * P₂ := by rw [← hQ_comm]
        _ = (codeProj Hc hHc * codeProj Hc hHc) * (P₂ * P₂) := by simp [Matrix.mul_assoc]
        _ = Q := by rw [hPc.1, hP₂.1]
    · simp only [Q, Matrix.conjTranspose_mul, hP₂.2.1, hPc.2.1, hQ_comm]
  have hP2P1P2 : P₂ * P₁ * P₂ = ((Hfc.card : ℂ) / (Hf₁.card : ℂ)) • Q := by
    have hterm : ∀ g ∈ Hf₁, P₂ * g * P₂ = if g ∈ Hfc then g * P₂ else 0 := by
      intro g hg
      have hgH₁ : g ∈ H₁ := (Set.Finite.mem_toFinset _).mp hg
      by_cases hgc : g ∈ Hfc
      · rw [if_pos hgc]
        have hcomm_P2 : P₂ * g = g * P₂ := by
          rw [hP2_eq]; unfold codeProj
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun h hh => ?_
          exact (((Set.Finite.mem_toFinset _).mp hgc).2 h ((Set.Finite.mem_toFinset _).mp hh)).symm
        rw [hcomm_P2, Matrix.mul_assoc, hP₂.1]
      · rw [if_neg hgc]
        have hnotc : ¬ ∀ h ∈ H₂, g * h = h * g := fun hall =>
          hgc ((Set.Finite.mem_toFinset _).mpr ⟨hgH₁, hall⟩)
        push Not at hnotc
        obtain ⟨h₀, hh₀, hne⟩ := hnotc
        have hanti : g * h₀ = -(h₀ * g) :=
          (signedPauli_comm_or_anticomm (hH₁.2.2.1 g hgH₁) (hH₂.2.2.1 h₀ hh₀)).resolve_left hne
        have hP2h₀ := codeProj_mul_mem hH₂ hh₀
        rw [← hP2_eq] at hP2h₀
        have heq : P₂ * g * P₂ = -(P₂ * g * P₂) := by
          calc P₂ * g * P₂ = P₂ * g * (h₀ * P₂) := by rw [hP2h₀.1]
            _ = P₂ * (g * h₀) * P₂ := by simp [Matrix.mul_assoc]
            _ = P₂ * (-(h₀ * g)) * P₂ := by rw [hanti]
            _ = -((P₂ * h₀) * g * P₂) := by simp [Matrix.mul_assoc]
            _ = -(P₂ * g * P₂) := by rw [hP2h₀.2]
        have h2 : (2 : ℂ) • (P₂ * g * P₂) = 0 := by
          rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp heq
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hcard_c_ne : (Hfc.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr ⟨1, (Set.Finite.mem_toFinset _).mpr hHc.1⟩))
    calc P₂ * P₁ * P₂
        = ((Hf₁.card : ℂ)⁻¹) • ∑ g ∈ Hf₁, (P₂ * g * P₂) := by
            rw [hP1_eq]; unfold codeProj
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      _ = ((Hf₁.card : ℂ)⁻¹) • ∑ g ∈ Hf₁, (if g ∈ Hfc then g * P₂ else 0) := by
            congr 1; exact Finset.sum_congr rfl hterm
      _ = ((Hf₁.card : ℂ)⁻¹) • ∑ g ∈ Hfc, (g * P₂) := by
            congr 1; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hHfc_sub]
      _ = ((Hf₁.card : ℂ)⁻¹) • ((Hfc.card : ℂ) • (codeProj Hc hHc * P₂)) := by
            congr 1; unfold codeProj
            rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hcard_c_ne, one_smul, Matrix.sum_mul]
      _ = ((Hfc.card : ℂ) / (Hf₁.card : ℂ)) • Q := by
            rw [smul_smul, div_eq_inv_mul]
  -- Step 4: `η ^ 2 ≤ Hfc.card / Hf₁.card`
  have hnorm_id : ∀ v : QState n,
      normSq ((P₁ * P₂) *ᵥ v) = ((Hfc.card : ℝ) / (Hf₁.card : ℝ)) * normSq (Q *ᵥ v) := by
    intro v
    have h1 : normSq ((P₁ * P₂) *ᵥ v) = (inner v ((P₂ * P₁ * P₂) *ᵥ v)).re := by
      rw [normSq_eq_inner_re, inner_mulVec_left, Matrix.conjTranspose_mul, hP₁.2.1, hP₂.2.1,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc P₂ P₁ P₁, hP₁.1]
    rw [h1, hP2P1P2, Matrix.smul_mulVec, inner_smul_right]
    have hreal : ((Hfc.card : ℂ) / (Hf₁.card : ℂ)) = (((Hfc.card : ℝ) / (Hf₁.card : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.re_ofReal_mul, (normSq_proj_eq_and_le hQ_proj.1 hQ_proj.2 v).1]
  have hη_sq : η ^ 2 ≤ (Hfc.card : ℝ) / (Hf₁.card : ℝ) := by
    have hratio_nn : 0 ≤ (Hfc.card : ℝ) / (Hf₁.card : ℝ) := by positivity
    have hub : opNorm (P₁ * P₂) ≤ Real.sqrt ((Hfc.card : ℝ) / (Hf₁.card : ℝ)) := by
      unfold opNorm
      refine csSup_le ⟨0, ⟨0, by simp [vnorm, normSq], by simp [vnorm, normSq]⟩⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      unfold vnorm
      apply Real.sqrt_le_sqrt
      rw [hnorm_id v]
      have hv1 : normSq v ≤ 1 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
        rwa [Real.sq_sqrt (normSq_nonneg' v), one_pow] at hsq
      calc ((Hfc.card : ℝ) / (Hf₁.card : ℝ)) * normSq (Q *ᵥ v)
          ≤ ((Hfc.card : ℝ) / (Hf₁.card : ℝ)) * normSq v :=
            mul_le_mul_of_nonneg_left (normSq_proj_eq_and_le hQ_proj.1 hQ_proj.2 v).2 hratio_nn
        _ ≤ ((Hfc.card : ℝ) / (Hf₁.card : ℝ)) * 1 := mul_le_mul_of_nonneg_left hv1 hratio_nn
        _ = (Hfc.card : ℝ) / (Hf₁.card : ℝ) := mul_one _
    rw [hη] at hub
    have hsq := pow_le_pow_left₀ (le_of_lt hηpos) hub 2
    rwa [Real.sq_sqrt hratio_nn] at hsq
  -- Step 5: Since `η > 0`, `∃ w ≠ 0` fixed by every `g ∈ Hc` and `h ∈ H₂`, so `Hc * H₂` is a `IsSignedPauliGroup`!
  have hw_ex : ∃ w : QState n, w ≠ 0 ∧ (∀ g ∈ Hc, g *ᵥ w = w) ∧ (∀ h ∈ H₂, h *ᵥ w = w) := by
    have hne : ∃ v : QState n, vnorm ((P₁ * P₂) *ᵥ v) > 0 := by
      by_contra hall
      push Not at hall
      have hle0 : opNorm (P₁ * P₂) ≤ 0 := by
        unfold opNorm
        refine csSup_le ⟨0, ⟨0, by simp [vnorm, normSq], by simp [vnorm, normSq]⟩⟩ ?_
        rintro _ ⟨v, _, rfl⟩; exact hall v
      linarith
    obtain ⟨v, hv⟩ := hne
    have hns_pos : 0 < normSq ((P₁ * P₂) *ᵥ v) := by
      by_contra hle; push Not at hle
      have h0 : vnorm ((P₁ * P₂) *ᵥ v) = 0 := Real.sqrt_eq_zero_of_nonpos hle
      linarith
    rw [hnorm_id v] at hns_pos
    have hQ_pos : 0 < normSq (Q *ᵥ v) := by
      by_contra hle; push Not at hle
      have h0 : normSq (Q *ᵥ v) = 0 := le_antisymm hle (normSq_nonneg' _)
      rw [h0, mul_zero] at hns_pos; exact lt_irrefl _ hns_pos
    refine ⟨Q *ᵥ v, ?_, ?_, ?_⟩
    · intro h0; rw [h0] at hQ_pos; simp [normSq] at hQ_pos
    · intro g hg
      have hgPc := (codeProj_mul_mem hHc hg).1
      calc g *ᵥ (Q *ᵥ v) = (g * codeProj Hc hHc * P₂) *ᵥ v := by simp [Q, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Q *ᵥ v := by rw [hgPc]
    · intro h hh
      have hhP2 := (codeProj_mul_mem hH₂ hh).1
      rw [← hP2_eq] at hhP2
      calc h *ᵥ (Q *ᵥ v) = (h * (P₂ * codeProj Hc hHc)) *ᵥ v := by rw [← hQ_comm, Matrix.mulVec_mulVec]
        _ = ((h * P₂) * codeProj Hc hHc) *ᵥ v := by rw [Matrix.mul_assoc]
        _ = (P₂ * codeProj Hc hHc) *ᵥ v := by rw [hhP2]
        _ = Q *ᵥ v := by rw [← hQ_comm]
  obtain ⟨w, hw_ne, hw_Hc, hw_H₂⟩ := hw_ex
  let H₁₂ : Set (Op n) := {x | ∃ g ∈ Hc, ∃ h ∈ H₂, x = g * h}
  have hw_H₁₂ : ∀ x ∈ H₁₂, x *ᵥ w = w := by
    rintro x ⟨g, hg, h, hh, rfl⟩
    rw [← Matrix.mulVec_mulVec, hw_H₂ h hh, hw_Hc g hg]
  have hH₁₂ : IsSignedPauliGroup H₁₂ := by
    refine ⟨⟨1, hHc.1, 1, hH₂.1, by simp⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨g₁, hg₁, h₁, hh₁, rfl⟩ _ ⟨g₂, hg₂, h₂, hh₂, rfl⟩
      refine ⟨g₁ * g₂, hHc.2.1 g₁ hg₁ g₂ hg₂, h₁ * h₂, hH₂.2.1 h₁ hh₁ h₂ hh₂, ?_⟩
      calc (g₁ * h₁) * (g₂ * h₂) = g₁ * (h₁ * g₂) * h₂ := by simp [Matrix.mul_assoc]
        _ = g₁ * (g₂ * h₁) * h₂ := by rw [(hg₂.2 h₁ hh₁).symm]
        _ = (g₁ * g₂) * (h₁ * h₂) := by simp [Matrix.mul_assoc]
    · rintro x ⟨g, hg, h, hh, rfl⟩
      -- `g * h` is `I^c • pauliW r`, and `(g * h) *ᵥ w = w` with `w ≠ 0` forces `(g * h)² = 1`, hence `c ∈ {0, 2}`!
      obtain ⟨p, hp⟩ := hHc.2.2.1 g hg
      obtain ⟨q, hq⟩ := hH₂.2.2.1 h hh
      obtain ⟨c, hc⟩ := pauliW_mul_exists p q
      have hmul_c : ∃ d : Fin 4, g * h = Complex.I ^ d.val • pauliW (p + q) := by
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact ⟨c, hc⟩
        · exact ⟨⟨(c.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, by
            rw [Matrix.mul_neg, hc, ← neg_smul, ← I_pow_mod_four, pow_add, Complex.I_sq]; ring_nf⟩
        · exact ⟨⟨(c.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, by
            rw [Matrix.neg_mul, hc, ← neg_smul, ← I_pow_mod_four, pow_add, Complex.I_sq]; ring_nf⟩
        · exact ⟨c, by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hc]⟩
      obtain ⟨d, hd⟩ := hmul_c
      have hfix : (g * h) *ᵥ w = w := hw_H₁₂ (g * h) ⟨g, hg, h, hh, rfl⟩
      have hfix2 : ((g * h) * (g * h)) *ᵥ w = w := by
        rw [← Matrix.mulVec_mulVec, hfix, hfix]
      have hsq : (g * h) * (g * h) = (Complex.I ^ d.val) ^ 2 • (1 : Op n) := by
        rw [hd, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliW_mul_self, sq]
      fin_cases d
      · exact ⟨p + q, Or.inl (by simpa using hd)⟩
      · exfalso
        rw [hsq] at hfix2
        change ((Complex.I ^ 1) ^ 2 • (1 : Op n)) *ᵥ w = w at hfix2
        rw [pow_one, Complex.I_sq, Matrix.smul_mulVec, Matrix.one_mulVec, neg_one_smul] at hfix2
        have h2w : (2 : ℂ) • w = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hfix2.symm
        exact hw_ne ((smul_eq_zero.mp h2w).resolve_left (by norm_num))
      · exact ⟨p + q, Or.inr (by
          show g * h = -pauliW (p + q)
          rw [hd]; change Complex.I ^ 2 • pauliW (p + q) = -pauliW (p + q)
          rw [Complex.I_sq, neg_one_smul])⟩
      · exfalso
        rw [hsq] at hfix2
        change ((Complex.I ^ 3) ^ 2 • (1 : Op n)) *ᵥ w = w at hfix2
        have hI6 : (Complex.I ^ 3) ^ 2 = -1 := by
          have : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
          rw [this, neg_sq, Complex.I_sq]
        rw [hI6, Matrix.smul_mulVec, Matrix.one_mulVec, neg_one_smul] at hfix2
        have h2w : (2 : ℂ) • w = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hfix2.symm
        exact hw_ne ((smul_eq_zero.mp h2w).resolve_left (by norm_num))
    · rintro _ ⟨g₁, hg₁, h₁, hh₁, rfl⟩ _ ⟨g₂, hg₂, h₂, hh₂, rfl⟩
      calc (g₁ * h₁) * (g₂ * h₂) = (g₁ * g₂) * (h₁ * h₂) := by
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc h₁, (hg₂.2 h₁ hh₁).symm, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (g₂ * g₁) * (h₂ * h₁) := by rw [hHc.2.2.2.1 g₁ hg₁ g₂ hg₂, hH₂.2.2.2.1 h₁ hh₁ h₂ hh₂]
        _ = (g₂ * h₂) * (g₁ * h₁) := by
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc g₁, hg₁.2 h₂ hh₂, Matrix.mul_assoc, Matrix.mul_assoc]
    · intro hneg
      have hfix := hw_H₁₂ (-1) hneg
      rw [Matrix.neg_mulVec, Matrix.one_mulVec] at hfix
      have h2w : (2 : ℂ) • w = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hfix.symm
      exact hw_ne ((smul_eq_zero.mp h2w).resolve_left (by norm_num))
  -- Step 6: `H_int := H₁ ∩ H₂`, fiber count `|Hc| * |H₂| = |H₁₂| * |H_int| ≤ 2^n * |H_int|`
  let Hint : Set (Op n) := H₁ ∩ H₂
  have hHint : IsSignedPauliGroup Hint :=
    ⟨⟨hH₁.1, hH₂.1⟩,
     fun g hg h hh => ⟨hH₁.2.1 g hg.1 h hh.1, hH₂.2.1 g hg.2 h hh.2⟩,
     fun g hg => hH₁.2.2.1 g hg.1,
     fun g hg h hh => hH₁.2.2.2.1 g hg.1 h hh.1,
     fun hneg => hH₁.2.2.2.2 hneg.1⟩
  let Hf12 := (isSignedPauliGroup_finite hH₁₂).toFinset
  let Hfint := (isSignedPauliGroup_finite hHint).toFinset
  have hdim12 : Module.finrank ℂ (fixedSpace H₁₂) * Hf12.card = 2 ^ n :=
    finrank_mul_card_eq_two_pow H₁₂ hH₁₂
  have hdim12_pos : 1 ≤ Module.finrank ℂ (fixedSpace H₁₂) := by
    have hw_mem : w ∈ fixedSpace H₁₂ := (mem_fixedSpace_iff H₁₂ w).mpr hw_H₁₂
    have hne : Nontrivial (fixedSpace H₁₂) := ⟨⟨⟨w, hw_mem⟩, 0, fun h => hw_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hHf12_le : Hf12.card ≤ 2 ^ n := by nlinarith
  have hfiber : Hfc.card * Hf₂.card = Hf12.card * Hfint.card := by
    have hcard_prod : (Hfc ×ˢ Hf₂).card = Hfc.card * Hf₂.card := Finset.card_product Hfc Hf₂
    rw [← hcard_prod]
    have hmaps : ∀ p ∈ Hfc ×ˢ Hf₂, p.1 * p.2 ∈ Hf12 := by
      rintro ⟨g, h⟩ hgh
      rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hgh
      rw [Set.Finite.mem_toFinset]
      exact ⟨g, hgh.1, h, hgh.2, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    rcases hx with ⟨g₀, hg₀, h₀, hh₀, rfl⟩
    refine Finset.card_bij (fun p _ => p.1 * g₀) ?_ ?_ ?_
    · rintro ⟨g, h⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Hfc, Hf₂, Set.Finite.mem_toFinset] at hp
      rcases hp with ⟨⟨hg, hh⟩, hmul⟩
      rw [Set.Finite.mem_toFinset]
      have hgg₀ : g * g₀ = h₀ * h := by
        have h1 := congrArg (fun M => g * M * h) (show g₀ * h₀ = g * h from hmul.symm)
        -- Simpler: multiply `g * h = g₀ * h₀` on left by `g₀`? Even better: `g₀` commutes with `g` and `h`!
        calc g * g₀ = (g * h) * (h * g₀) := by
                rw [Matrix.mul_assoc, ← Matrix.mul_assoc h, signedPauli_mul_self (hH₂.2.2.1 h hh), Matrix.one_mul]
          _ = (g₀ * h₀) * (h * g₀) := by rw [hmul]
          _ = (g₀ * h₀) * (g₀ * h) := by rw [(hg₀.2 h hh).symm]
          _ = (g₀ * g₀) * (h₀ * h) := by
                rw [Matrix.mul_assoc, ← Matrix.mul_assoc h₀, (hg₀.2 h₀ hh₀).symm, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = h₀ * h := by rw [signedPauli_mul_self (hHc.2.2.1 g₀ hg₀), Matrix.one_mul]
      exact ⟨hH₁.2.1 g hg.1 g₀ hg₀.1, hgg₀ ▸ hH₂.2.1 h₀ hh₀ h hh⟩
    · rintro ⟨g₁, h₁⟩ hp₁ ⟨g₂, h₂⟩ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Hfc, Hf₂, Set.Finite.mem_toFinset] at hp₁ hp₂
      have hg_eq : g₁ = g₂ := by
        have := congrArg (· * g₀) heq
        simpa [Matrix.mul_assoc, signedPauli_mul_self (hHc.2.2.1 g₀ hg₀)] using this
      have hh_eq : h₁ = h₂ := by
        have hmul : g₁ * h₁ = g₁ * h₂ := hp₁.2.trans (hp₂.2.symm.trans (by rw [hg_eq]))
        have := congrArg (g₁ * ·) hmul
        simpa [← Matrix.mul_assoc, signedPauli_mul_self (hHc.2.2.1 g₁ hp₁.1.1)] using this
      exact Prod.ext hg_eq hh_eq
    · intro k hk
      rw [Set.Finite.mem_toFinset] at hk
      have hkHc : k ∈ Hc := ⟨hk.1, fun h hh => hH₂.2.2.2.1 k hk.2 h hh⟩
      refine ⟨(k * g₀, k * h₀), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Hfc, Hf₂, Set.Finite.mem_toFinset]
        refine ⟨⟨hHc.2.1 k hkHc g₀ hg₀, hH₂.2.1 k hk.2 h₀ hh₀⟩, ?_⟩
        calc (k * g₀) * (k * h₀) = (k * k) * (g₀ * h₀) := by
                rw [Matrix.mul_assoc, ← Matrix.mul_assoc g₀, (hHc.2.2.2.1 g₀ hg₀ k hkHc),
                  Matrix.mul_assoc, Matrix.mul_assoc]
          _ = g₀ * h₀ := by rw [signedPauli_mul_self (hHint.2.2.1 k hk), Matrix.one_mul]
      · rw [Matrix.mul_assoc, signedPauli_mul_self (hHc.2.2.1 g₀ hg₀), Matrix.mul_one]
  -- Conclude with `C = fixedSpace Hint`!
  refine ⟨fixedSpace Hint, ⟨Hint, hHint, rfl⟩, ?_, ?_, ?_⟩
  · intro v hv; rw [mem_fixedSpace_iff] at hv ⊢; exact fun g hg => hv g hg.1
  · intro v hv; rw [mem_fixedSpace_iff] at hv ⊢; exact fun g hg => hv g hg.2
  · have hdim1 := finrank_mul_card_eq_two_pow H₁ hH₁
    have hdim2 := finrank_mul_card_eq_two_pow H₂ hH₂
    have hdimC := finrank_mul_card_eq_two_pow Hint hHint
    have h1_pos : (0 : ℝ) < Hf₁.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, (Set.Finite.mem_toFinset _).mpr hH₁.1⟩)
    have h2_pos : (0 : ℝ) < Hf₂.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, (Set.Finite.mem_toFinset _).mpr hH₂.1⟩)
    have hint_pos : (0 : ℝ) < Hfint.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, (Set.Finite.mem_toFinset _).mpr hHint.1⟩)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hd1 : (Module.finrank ℂ (fixedSpace H₁) : ℝ) * (Hf₁.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hdim1
    have hd2 : (Module.finrank ℂ (fixedSpace H₂) : ℝ) * (Hf₂.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hdim2
    have hdC : (Module.finrank ℂ (fixedSpace Hint) : ℝ) * (Hfint.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hdimC
    have hfib_r : (Hfc.card : ℝ) * (Hf₂.card : ℝ) ≤ (2 : ℝ) ^ n * (Hfint.card : ℝ) := by
      have h1 : Hfc.card * Hf₂.card ≤ 2 ^ n * Hfint.card := by
        rw [hfiber]; exact Nat.mul_le_mul_right _ hHf12_le
      exact_mod_cast h1
    have hη_mul : η ^ 2 * (Hf₁.card : ℝ) ≤ (Hfc.card : ℝ) := (le_div_iff₀ h1_pos).mp hη_sq
    have hkey : η ^ 2 * (Module.finrank ℂ (fixedSpace Hint) : ℝ) ≤
        (Module.finrank ℂ (fixedSpace H₁) : ℝ) * (Module.finrank ℂ (fixedSpace H₂) : ℝ) := by
      have hscale : 0 < (Hf₁.card : ℝ) * (Hf₂.card : ℝ) * (Hfint.card : ℝ) := by positivity
      refine le_of_mul_le_mul_right ?_ hscale
      calc η ^ 2 * (Module.finrank ℂ (fixedSpace Hint) : ℝ) * ((Hf₁.card : ℝ) * (Hf₂.card : ℝ) * (Hfint.card : ℝ))
          = ((Module.finrank ℂ (fixedSpace Hint) : ℝ) * (Hfint.card : ℝ)) * (η ^ 2 * (Hf₁.card : ℝ)) * (Hf₂.card : ℝ) := by ring
        _ = (2 : ℝ) ^ n * (η ^ 2 * (Hf₁.card : ℝ)) * (Hf₂.card : ℝ) := by rw [hdC]
        _ ≤ (2 : ℝ) ^ n * (Hfc.card : ℝ) * (Hf₂.card : ℝ) := by
            gcongr
        _ = (2 : ℝ) ^ n * ((Hfc.card : ℝ) * (Hf₂.card : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (Hfint.card : ℝ)) := by
            gcongr
        _ = ((Module.finrank ℂ (fixedSpace H₁) : ℝ) * (Hf₁.card : ℝ)) *
            (((Module.finrank ℂ (fixedSpace H₂) : ℝ) * (Hf₂.card : ℝ)) * (Hfint.card : ℝ)) := by rw [hd1, hd2]
        _ = (Module.finrank ℂ (fixedSpace H₁) : ℝ) * (Module.finrank ℂ (fixedSpace H₂) : ℝ) *
            ((Hf₁.card : ℝ) * (Hf₂.card : ℝ) * (Hfint.card : ℝ)) := by ring
    exact (le_div_iff₀ (sq_pos_of_pos hηpos)).mpr (by linarith)


/-! ## Lemma 3.3 (State clustering dichotomy; arXiv:2610.06819v1, p. 12) -/

private lemma inner_cauchy_schwarz {n : ℕ} (v w : QState n) :
    ‖inner v w‖ ≤ vnorm v * vnorm w := by
  have h1 : ‖inner v w‖ ^ 2 ≤ normSq v * normSq w := by
    unfold inner normSq
    calc ‖∑ x : Bits n, conj (v x) * w x‖ ^ 2
        ≤ (∑ x : Bits n, ‖conj (v x) * w x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ x : Bits n, ‖v x‖ * ‖w x‖) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, RCLike.norm_conj]
      _ ≤ (∑ x : Bits n, ‖v x‖ ^ 2) * (∑ x : Bits n, ‖w x‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ‖inner v w‖ ≤ Real.sqrt (normSq v * normSq w) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_mul (normSq_nonneg v)] at h2

private lemma vnorm_mulVec_le_opNorm {n : ℕ} (A : Op n) (v : QState n) :
    vnorm (A *ᵥ v) ≤ opNorm A * vnorm v := by
  by_cases hv : vnorm v = 0
  · have hv0 : v = 0 := by
      have hns : normSq v = 0 := by
        have hsq : Real.sqrt (normSq v) ^ 2 = 0 ^ 2 := congrArg (· ^ 2) hv
        rwa [Real.sq_sqrt (normSq_nonneg v), zero_pow (by norm_num)] at hsq
      ext x
      have hle : ‖v x‖ ^ 2 ≤ 0 := by
        rw [← hns]
        exact Finset.single_le_sum (fun y _ => sq_nonneg ‖v y‖) (Finset.mem_univ x)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v x)])
    simp [hv0, hv, vnorm, normSq]
  · have hv_pos : 0 < vnorm v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
    let u : QState n := ((vnorm v : ℂ)⁻¹) • v
    have hu_norm : vnorm u = 1 := by
      unfold vnorm normSq u
      have hs : ∑ x : Bits n, ‖((vnorm v : ℂ)⁻¹ • v) x‖ ^ 2 = (vnorm v)⁻¹ ^ 2 * normSq v := by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hv_pos), mul_pow, ← Finset.mul_sum]
        rfl
      rw [hs, show normSq v = vnorm v ^ 2 from (Real.sq_sqrt (normSq_nonneg v)).symm,
        inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hv_pos)), Real.sqrt_one]
    have hbdd : BddAbove ((fun w => vnorm (A *ᵥ w)) '' {w : QState n | vnorm w ≤ 1}) := by
      refine ⟨Real.sqrt (frobSq A), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      apply Real.sqrt_le_sqrt
      unfold normSq frobSq
      have hw1 : normSq w ≤ 1 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 2
        rwa [Real.sq_sqrt (normSq_nonneg w), one_pow] at hsq
      calc ∑ x, ‖(A *ᵥ w) x‖ ^ 2
          ≤ ∑ x, (∑ y, ‖A x y‖ ^ 2) * normSq w := Finset.sum_le_sum fun x _ => by
            calc ‖(A *ᵥ w) x‖ ^ 2 = ‖∑ y, A x y * w y‖ ^ 2 := rfl
              _ ≤ (∑ y, ‖A x y‖ * ‖w y‖) ^ 2 := by
                  have := norm_sum_le (Finset.univ : Finset (Bits n)) (fun y => A x y * w y)
                  simp_rw [norm_mul] at this
                  exact pow_le_pow_left₀ (norm_nonneg _) this 2
              _ ≤ (∑ y, ‖A x y‖ ^ 2) * (∑ y, ‖w y‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
              _ = (∑ y, ‖A x y‖ ^ 2) * normSq w := rfl
        _ = (∑ x, ∑ y, ‖A x y‖ ^ 2) * normSq w := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ x, ∑ y, ‖A x y‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hw1 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ∑ x, ∑ y, ‖A x y‖ ^ 2 := mul_one _
    have hAu : vnorm (A *ᵥ u) ≤ opNorm A :=
      le_csSup hbdd ⟨u, le_of_eq hu_norm, rfl⟩
    have hscale : vnorm (A *ᵥ u) = (vnorm v)⁻¹ * vnorm (A *ᵥ v) := by
      have hs : normSq (A *ᵥ u) = (vnorm v)⁻¹ ^ 2 * normSq (A *ᵥ v) := by
        unfold normSq u
        rw [Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hv_pos), mul_pow, ← Finset.mul_sum]
      change Real.sqrt (normSq (A *ᵥ u)) = (vnorm v)⁻¹ * Real.sqrt (normSq (A *ᵥ v))
      rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hv_pos))]
    rw [hscale] at hAu
    calc vnorm (A *ᵥ v) = vnorm v * ((vnorm v)⁻¹ * vnorm (A *ᵥ v)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hv_pos), one_mul]
      _ ≤ vnorm v * opNorm A := mul_le_mul_of_nonneg_left hAu (le_of_lt hv_pos)
      _ = opNorm A * vnorm v := mul_comm _ _

lemma stabilizerState_mem_dim1_code {n : ℕ} (s : QState n) (hs : IsStabilizerState s) :
    ∃ C : Submodule ℂ (QState n), IsStabilizerCode C ∧ s ∈ C ∧ Module.finrank ℂ C = 1 := by
  classical
  obtain ⟨U, hU, rfl⟩ := hs
  have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hU2 : U * Uᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU.1
  -- All diagonal Paulis `Z^z`: `H₀ = {pauliW (0, z)}`
  let H₀ : Set (Op n) := {M | ∃ z : Fin n → ZMod 2, M = pauliW (0, z)}
  let H : Set (Op n) := {M | ∃ z : Fin n → ZMod 2, M = U * pauliW (0, z) * Uᴴ}
  have hconj_mul : ∀ A B : Op n, (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
    intro A B
    calc (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * (B * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = U * (A * B) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hconj_cancel : ∀ A : Op n, Uᴴ * (U * A * Uᴴ) * U = A := by
    intro A
    calc Uᴴ * (U * A * Uᴴ) * U = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have hz_mul : ∀ z₁ z₂ : Fin n → ZMod 2, pauliW (0, z₁) * pauliW (0, z₂) = pauliW (0, z₁ + z₂) := by
    intro z₁ z₂
    ext y x
    simp only [Matrix.mul_apply, pauliW, Matrix.of_apply, Pi.zero_apply]
    have hdiag : ∀ (z : Fin n → ZMod 2) (a b : Bits n),
        (∏ i : Fin n, sigma1 0 (z i) (a i) (b i)) =
          if a = b then ∏ i : Fin n, (-1 : ℂ) ^ ((z i).val * (bit (b i)).val) else 0 := by
      intro z a b
      have hterm : ∀ i : Fin n, sigma1 0 (z i) (a i) (b i) =
          if a i = b i then (-1 : ℂ) ^ ((z i).val * (bit (b i)).val) else 0 := by
        intro i; unfold sigma1
        rcases zmod2_eq_0_or_1 (z i) with hz | hz <;> cases a i <;> cases b i <;>
          simp [bit, hz, zmod2_val_0, zmod2_val_1, zmod2_0_ne_1, zmod2_1_ne_0]
      simp_rw [hterm]
      exact prod_ite_eq_zero a b _
    simp_rw [hdiag]
    rw [Finset.sum_eq_single x]
    · by_cases hyx : y = x
      · rw [hyx]; simp only [ite_true, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Pi.add_apply]
        rcases zmod2_eq_0_or_1 (z₁ i) with h1 | h1 <;> rcases zmod2_eq_0_or_1 (z₂ i) with h2 | h2 <;>
          cases hxi : x i <;> simp [h1, h2, hxi, bit, zmod2_val_0, zmod2_val_1, zmod2_1_add_1]
      · rw [if_neg hyx, if_neg hyx, zero_mul]
    · intro b _ hbx; rw [if_neg hbx, mul_zero]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have hH_spg : IsSignedPauliGroup H := by
    refine ⟨⟨0, by change (1 : Op n) = U * pauliW (0 : PBar n) * Uᴴ; rw [pauliW_zero_eq_one, Matrix.mul_one, hU2]⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
      refine ⟨z₁ + z₂, ?_⟩
      calc (U * pauliW (0, z₁) * Uᴴ) * (U * pauliW (0, z₂) * Uᴴ)
          = U * pauliW (0, z₁) * (Uᴴ * U) * pauliW (0, z₂) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (pauliW (0, z₁) * pauliW (0, z₂)) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = U * pauliW (0, z₁ + z₂) * Uᴴ := by rw [hz_mul]
    · rintro _ ⟨z, rfl⟩
      -- `U * pauliW (0, z) * Uᴴ` is Hermitian AND in `pauliGroup n` -> `IsSignedPauli`!
      obtain ⟨q, c, hc⟩ := conjClass_exists hU (0, z)
      have hherm : (U * pauliW (0, z) * Uᴴ)ᴴ = U * pauliW (0, z) * Uᴴ := by
        simp [Matrix.conjTranspose_mul, pauliW_conjTranspose, Matrix.mul_assoc]
      rw [hc] at hherm
      rw [Matrix.conjTranspose_smul, pauliW_conjTranspose] at hherm
      have hconj : star (Complex.I ^ c.val) = Complex.I ^ c.val := by
        have hdiff : (star (Complex.I ^ c.val) - Complex.I ^ c.val) • pauliW q = 0 := by
          rw [sub_smul, hherm, sub_self]
        have hne : pauliW q ≠ 0 := by
          intro h0; have := pauliW_mul_self q; rw [h0, Matrix.mul_zero] at this
          have h00 := congrArg (fun M : Op n => M (fun _ => false) (fun _ => false)) this
          simp at h00
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne)
      fin_cases c
      · exact ⟨q, Or.inl (by simpa using hc)⟩
      · exfalso; simp [Complex.star_def] at hconj
        have := congrArg Complex.im hconj; norm_num at this
      · exact ⟨q, Or.inr (by
          show U * pauliW (0, z) * Uᴴ = -pauliW q
          rw [hc]; change Complex.I ^ 2 • pauliW q = -pauliW q
          rw [Complex.I_sq, neg_one_smul])⟩
      · exfalso
        have hI3 : Complex.I ^ (3 : Fin 4).val = -Complex.I := by
          change Complex.I ^ 3 = -Complex.I; rw [pow_succ, Complex.I_sq]; ring
        change star (Complex.I ^ (3 : Fin 4).val) = Complex.I ^ (3 : Fin 4).val at hconj
        rw [hI3] at hconj; simp [Complex.star_def] at hconj
        have := congrArg Complex.im hconj; norm_num at this
    · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
      rw [hconj_mul, hconj_mul, hz_mul, hz_mul, add_comm]
    · rintro ⟨z, hz⟩
      have h1 : pauliW (0, z) = (-1 : Op n) := by
        rw [← hconj_cancel (pauliW (0, z)), ← hz]; simp [hU1]
      have h00 := congrArg (fun M : Op n => M (fun _ => false) (fun _ => false)) h1
      simp only [pauliW, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply_eq, Pi.zero_apply] at h00
      have hprod : (∏ i : Fin n, sigma1 0 (z i) false false) = 1 :=
        Finset.prod_eq_one fun i _ => by
          rcases zmod2_eq_0_or_1 (z i) with hi | hi <;> simp [sigma1, bit, hi, zmod2_val_0, zmod2_val_1]
      rw [hprod] at h00; norm_num at h00
  have hmem : U *ᵥ zeroState n ∈ fixedSpace H := by
    rw [mem_fixedSpace_iff]
    rintro _ ⟨z, rfl⟩
    have hz0 : pauliW (0, z) *ᵥ zeroState n = zeroState n := by
      ext y
      simp only [Matrix.mulVec, dotProduct, pauliW, Matrix.of_apply, zeroState, Pi.zero_apply]
      rw [Finset.sum_eq_single (fun _ => false)]
      · by_cases hy : y = fun _ => false
        · subst hy; simp only [ite_true, mul_one]
          exact Finset.prod_eq_one fun i _ => by
            rcases zmod2_eq_0_or_1 (z i) with hi | hi <;> simp [sigma1, bit, hi, zmod2_val_0, zmod2_val_1]
        · simp only [hy, ite_false, ite_true, mul_one]
          have hex : ∃ i, y i ≠ false := by by_contra h; push Not at h; exact hy (funext h)
          obtain ⟨i, hi⟩ := hex
          have hne_bit : bit true ≠ bit false + 0 := by simp [bit, zmod2_1_ne_0]
          have hytrue : y i = true := by cases h' : y i <;> simp_all
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by
            unfold sigma1; rw [hytrue, if_neg hne_bit])
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    calc (U * pauliW (0, z) * Uᴴ) *ᵥ (U *ᵥ zeroState n)
        = (U * pauliW (0, z) * (Uᴴ * U)) *ᵥ zeroState n := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ (pauliW (0, z) *ᵥ zeroState n) := by rw [hU1, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = U *ᵥ zeroState n := by rw [hz0]
  have hcardH : (isSignedPauliGroup_finite hH_spg).toFinset.card = 2 ^ n := by
    let eH : (Fin n → ZMod 2) ≃ {M : Op n // M ∈ (isSignedPauliGroup_finite hH_spg).toFinset} :=
      Equiv.ofBijective
        (fun z => ⟨U * pauliW (0, z) * Uᴴ, (Set.Finite.mem_toFinset _).mpr ⟨z, rfl⟩⟩)
        ⟨by
          intro z₁ z₂ heq
          have h1 : U * pauliW (0, z₁) * Uᴴ = U * pauliW (0, z₂) * Uᴴ := congrArg Subtype.val heq
          have h2 : pauliW (0, z₁) = pauliW (0, z₂) := by
            rw [← hconj_cancel (pauliW (0, z₁)), h1, hconj_cancel]
          have h3 := pauliW_eq_smul_iff 0 0 (0, z₁) (0, z₂) (by simpa using h2)
          exact congrArg Prod.snd h3,
         by
          rintro ⟨M, hM⟩
          obtain ⟨z, rfl⟩ := (Set.Finite.mem_toFinset _).mp hM
          exact ⟨z, rfl⟩⟩
    have hc := Fintype.card_congr eH
    rw [Fintype.card_coe, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc
    exact hc.symm
  have hdim_eq : Module.finrank ℂ (fixedSpace H) = 1 := by
    have hprod := finrank_mul_card_eq_two_pow H hH_spg
    rw [hcardH] at hprod
    have h2pos : 0 < 2 ^ n := Nat.two_pow_pos n
    exact Nat.eq_of_mul_eq_mul_right h2pos (by simpa using hprod)
  exact ⟨fixedSpace H, ⟨H, hH_spg, rfl⟩, hmem, hdim_eq⟩

private lemma inner_finset_sum_left {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → QState n) (w : QState n) :
    inner (∑ a ∈ S, f a) w = ∑ a ∈ S, inner (f a) w := by
  unfold inner
  simp only [Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

private lemma inner_finset_sum_right {n : ℕ} {ι : Type*} (S : Finset ι) (v : QState n) (f : ι → QState n) :
    inner v (∑ a ∈ S, f a) = ∑ a ∈ S, inner v (f a) := by
  unfold inner
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

set_option maxHeartbeats 600000 in
theorem lemma_3_3 {n : ℕ} (K r : ℕ) (hK : 2 ≤ K) (hr : 2 ≤ r) (hrK : r ≤ K) (t : ℕ)
    (ht : t ≤ K) (c : Fin t → ℂ) (s : Fin t → QState n) (hs : ∀ i, IsStabilizerState (s i))
    (v : QState n) (hv : v = ∑ i, c i • s i) :
    (∃ C : Submodule ℂ (QState n), IsStabilizerCode C ∧
        (Module.finrank ℂ C : ℝ) ≤ (2 * (K : ℝ)) ^ (4 * r) ∧ r ≤ countIn s C) ∨
      lamS v ^ 2 ≤ (2 * (K : ℝ)) ^ (4 * r) * normSq v := by
  classical
  have h2K_ge : (1 : ℝ) ≤ 2 * (K : ℝ) := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by linarith
  -- Partition of `Fin t` into disjoint nonempty clusters with stabilizer codes of bounded dimension
  let ValidPart (m : ℕ) (I : Fin m → Finset (Fin t)) (C : Fin m → Submodule ℂ (QState n)) : Prop :=
    (∀ a, (I a).Nonempty) ∧
    (∀ a b, a ≠ b → Disjoint (I a) (I b)) ∧
    (∀ i : Fin t, ∃ a : Fin m, i ∈ I a) ∧
    (∀ a, IsStabilizerCode (C a)) ∧
    (∀ a, ∀ i ∈ I a, s i ∈ C a) ∧
    (∀ a, (Module.finrank ℂ (C a) : ℝ) ≤ (2 * (K : ℝ)) ^ (2 * ((I a).card - 1)))
  -- Strong induction on the number of clusters `m`!
  have hind : ∀ (m : ℕ), ∀ (I : Fin m → Finset (Fin t)) (C : Fin m → Submodule ℂ (QState n)),
      ValidPart m I C →
      (∀ a, (I a).card < r) →
      (∃ C₀ : Submodule ℂ (QState n), IsStabilizerCode C₀ ∧
          (Module.finrank ℂ C₀ : ℝ) ≤ (2 * (K : ℝ)) ^ (4 * r) ∧ r ≤ countIn s C₀) ∨
        lamS v ^ 2 ≤ (2 * (K : ℝ)) ^ (4 * r) * normSq v := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro I C hV hlt
      rcases hV with ⟨hNe, hDisj, hCov, hCode, hIn, hDim⟩
      -- Bound `m ≤ t ≤ K` from disjoint nonempty clusters in `Fin t`!
      have hm_le_t : m ≤ t := by
        let pick : Fin m → Fin t := fun a => (hNe a).choose
        have hpick_inj : Function.Injective pick := by
          intro a b hab
          by_contra hne
          have hmem_b : pick a ∈ I b := hab ▸ (hNe b).choose_spec
          exact Finset.disjoint_left.mp (hDisj a b hne) (hNe a).choose_spec hmem_b
        have hle := Fintype.card_le_of_injective pick hpick_inj
        simpa using hle
      have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans hm_le_t ht
      -- Choose orthogonal projector `P a` for each cluster `a`
      have hP_ex : ∀ a : Fin m, ∃ P : Op n, IsOrthProj P (C a) := by
        intro a
        obtain ⟨H, hH, hCe⟩ := hCode a
        exact ⟨codeProj H hH, hCe ▸ codeProj_isOrthProj H hH⟩
      let P : Fin m → Op n := fun a => Classical.choose (hP_ex a)
      have hP : ∀ a, IsOrthProj (P a) (C a) := fun a => Classical.choose_spec (hP_ex a)
      -- Dichotomy: does there exist `a ≠ b` with `opNorm (P a * P b) ≥ 1 / (2 * K)`?
      by_cases hmerge : ∃ a b : Fin m, a ≠ b ∧ (1 : ℝ) / (2 * (K : ℝ)) ≤ opNorm (P a * P b)
      · obtain ⟨a, b, hab, hη_ge⟩ := hmerge
        have hη_pos : 0 < opNorm (P a * P b) := lt_of_lt_of_le (by positivity) hη_ge
        obtain ⟨Cab, hCab_code, hCa_le, hCb_le, hCab_dim⟩ :=
          lemma_3_2 (C a) (C b) (hCode a) (hCode b) (P a) (P b) (hP a) (hP b)
            (opNorm (P a * P b)) rfl hη_pos
        have hIab_card : (I a ∪ I b).card = (I a).card + (I b).card :=
          Finset.card_union_of_disjoint (hDisj a b hab)
        have hCab_dim' : (Module.finrank ℂ Cab : ℝ) ≤ (2 * (K : ℝ)) ^ (2 * ((I a ∪ I b).card - 1)) := by
          have ha1 : 1 ≤ (I a).card := Finset.card_pos.mpr (hNe a)
          have hb1 : 1 ≤ (I b).card := Finset.card_pos.mpr (hNe b)
          have hη_sq_inv : 1 / opNorm (P a * P b) ^ 2 ≤ (2 * (K : ℝ)) ^ 2 := by
            have h1 : (1 / (2 * (K : ℝ))) ^ 2 ≤ opNorm (P a * P b) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hη_ge 2
            rw [div_le_iff₀ (sq_pos_of_pos hη_pos)]
            calc (1 : ℝ) = (2 * (K : ℝ)) ^ 2 * (1 / (2 * (K : ℝ))) ^ 2 := by field_simp [ne_of_gt h2K_pos]
              _ ≤ (2 * (K : ℝ)) ^ 2 * opNorm (P a * P b) ^ 2 :=
                  mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          have hexp : 2 * ((I a).card - 1) + 2 * ((I b).card - 1) + 2 =
              2 * ((I a ∪ I b).card - 1) := by omega
          calc (Module.finrank ℂ Cab : ℝ)
              ≤ (Module.finrank ℂ (C a) : ℝ) * (Module.finrank ℂ (C b) : ℝ) / opNorm (P a * P b) ^ 2 := hCab_dim
            _ = (Module.finrank ℂ (C a) : ℝ) * (Module.finrank ℂ (C b) : ℝ) * (1 / opNorm (P a * P b) ^ 2) := by ring
            _ ≤ (2 * (K : ℝ)) ^ (2 * ((I a).card - 1)) * (2 * (K : ℝ)) ^ (2 * ((I b).card - 1)) * (2 * (K : ℝ)) ^ 2 := by
                gcongr
                · exact hDim a
                · exact hDim b
            _ = (2 * (K : ℝ)) ^ (2 * ((I a).card - 1) + 2 * ((I b).card - 1) + 2) := by
                rw [pow_add, pow_add]
            _ = (2 * (K : ℝ)) ^ (2 * ((I a ∪ I b).card - 1)) := by rw [hexp]
        -- Check whether the merged cluster `I a ∪ I b` has reached size `≥ r`!
        by_cases hbig : r ≤ (I a ∪ I b).card
        · left
          refine ⟨Cab, hCab_code, ?_, ?_⟩
          · have hbound_exp : 2 * ((I a ∪ I b).card - 1) ≤ 4 * r := by
              have := hlt a; have := hlt b; omega
            calc (Module.finrank ℂ Cab : ℝ)
                ≤ (2 * (K : ℝ)) ^ (2 * ((I a ∪ I b).card - 1)) := hCab_dim'
              _ ≤ (2 * (K : ℝ)) ^ (4 * r) := pow_le_pow_right₀ h2K_ge hbound_exp
          · unfold countIn
            have hsub : I a ∪ I b ⊆ Finset.univ.filter (fun i => s i ∈ Cab) := by
              intro i hi
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ i, ?_⟩
              rcases Finset.mem_union.mp hi with hia | hib
              · exact hCa_le (hIn a i hia)
              · exact hCb_le (hIn b i hib)
            exact le_trans hbig (Finset.card_le_card hsub)
        · -- Otherwise `|I a ∪ I b| < r`, form a strictly smaller partition of size `m - 1` and invoke `ih`!
          have hm_pos : 1 ≤ m := by
            have := a.2; omega
          -- Reindex `Fin m \ {b}` via `Fin (m - 1)`!
          let e : Fin (m - 1) ≃ {x : Fin m // x ≠ b} :=
            (Fintype.equivFinOfCardEq (by
              have h1 : Fintype.card {x : Fin m // x = b} = 1 := Fintype.card_unique
              rw [Fintype.card_subtype_compl, Fintype.card_fin, h1])).symm
          let I' : Fin (m - 1) → Finset (Fin t) := fun j =>
            if (e j).1 = a then I a ∪ I b else I (e j).1
          let C' : Fin (m - 1) → Submodule ℂ (QState n) := fun j =>
            if (e j).1 = a then Cab else C (e j).1
          refine ih (m - 1) (by omega) I' C' ?_ ?_
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j; dsimp only [I']; split_ifs
              · exact (hNe a).mono Finset.subset_union_left
              · exact hNe _
            · intro j₁ j₂ hjne
              have hene : (e j₁).1 ≠ (e j₂).1 := fun h => hjne (e.injective (Subtype.ext h))
              dsimp only [I']
              split_ifs with h1 h2 h2
              · exact absurd (h1.trans h2.symm) hene
              · rw [Finset.disjoint_union_left]
                exact ⟨hDisj a _ (Ne.symm h2), hDisj b _ (Ne.symm (e j₂).2)⟩
              · rw [Finset.disjoint_union_right]
                exact ⟨hDisj _ a h1, hDisj _ b (e j₁).2⟩
              · exact hDisj _ _ hene
            · intro i
              obtain ⟨x, hx⟩ := hCov i
              by_cases hxb : x = b
              · subst hxb
                refine ⟨e.symm ⟨a, hab⟩, ?_⟩
                simp only [I', Equiv.apply_symm_apply, ite_true]
                exact Finset.mem_union_right _ hx
              · refine ⟨e.symm ⟨x, hxb⟩, ?_⟩
                simp only [I', Equiv.apply_symm_apply]
                split_ifs with hxa
                · subst hxa; exact Finset.mem_union_left _ hx
                · exact hx
            · intro j; by_cases hja : (e j).1 = a
              · simp only [C', hja, ite_true]; exact hCab_code
              · simp only [C', hja, ite_false]; exact hCode _
            · intro j i hi; by_cases hja : (e j).1 = a
              · simp only [I', C', hja, ite_true] at hi ⊢
                rcases Finset.mem_union.mp hi with hia | hib
                · exact hCa_le (hIn a i hia)
                · exact hCb_le (hIn b i hib)
              · simp only [I', C', hja, ite_false] at hi ⊢
                exact hIn _ i hi
            · intro j; by_cases hja : (e j).1 = a
              · have hIj : I' j = I a ∪ I b := if_pos hja
                have hCj : C' j = Cab := if_pos hja
                rw [hIj, hCj]; exact hCab_dim'
              · have hIj : I' j = I (e j).1 := if_neg hja
                have hCj : C' j = C (e j).1 := if_neg hja
                rw [hIj, hCj]; exact hDim _
          · intro j; dsimp only [I']; split_ifs
            · omega
            · exact hlt _
      · -- Subcase B: No pair `a ≠ b` has `opNorm (P a * P b) ≥ 1 / (2 * K)`!
        push Not at hmerge
        right
        let va : Fin m → QState n := fun a => ∑ i ∈ I a, c i • s i
        have hva_mem : ∀ a, va a ∈ C a := fun a =>
          Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hIn a i hi)
        have hv_eq : v = ∑ a : Fin m, va a := by
          rw [hv]
          have hbiUnion : (Finset.univ : Finset (Fin m)).biUnion I = Finset.univ := by
            ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
            exact hCov i
          rw [← hbiUnion, Finset.sum_biUnion (fun a _ b _ hab => hDisj a b hab)]
        -- Step B1: Cross-term bound `|inner (va a) (va b)| ≤ (1 / (2K)) * vnorm (va a) * vnorm (va b)` for `a ≠ b`
        have hcross : ∀ a b : Fin m, a ≠ b →
            ‖inner (va a) (va b)‖ ≤ (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) := by
          intro a b hab
          have hPa : P a *ᵥ va a = va a := ((hP a).2.2 (va a)).mp (hva_mem a)
          have hPb : P b *ᵥ va b = va b := ((hP b).2.2 (va b)).mp (hva_mem b)
          have hin_eq : inner (va a) (va b) = inner (va a) ((P a * P b) *ᵥ va b) := by
            conv_lhs => rw [← hPa, ← hPb]
            rw [inner_mulVec_left, (hP a).2.1, Matrix.mulVec_mulVec]
          rw [hin_eq]
          calc ‖inner (va a) ((P a * P b) *ᵥ va b)‖
              ≤ vnorm (va a) * vnorm ((P a * P b) *ᵥ va b) := inner_cauchy_schwarz _ _
            _ ≤ vnorm (va a) * (opNorm (P a * P b) * vnorm (va b)) :=
                mul_le_mul_of_nonneg_left (vnorm_mulVec_le_opNorm _ _) (Real.sqrt_nonneg _)
            _ ≤ vnorm (va a) * ((1 / (2 * (K : ℝ))) * vnorm (va b)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (le_of_lt (hmerge a b hab)) (Real.sqrt_nonneg _))
                  (Real.sqrt_nonneg _)
            _ = (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) := by ring
        -- Step B2: `normSq v ≥ (1 / 2) * ∑ a, normSq (va a)`
        have hnorm_lb : (1 / 2 : ℝ) * ∑ a : Fin m, normSq (va a) ≤ normSq v := by
          have hexp : normSq v = ∑ a : Fin m, normSq (va a) +
              ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (inner (va a) (va b)).re := by
            rw [hv_eq, normSq_eq_inner_re, inner_finset_sum_left, Complex.re_sum]
            have hrow : ∀ a : Fin m, (inner (va a) (∑ b : Fin m, va b)).re =
                normSq (va a) + ∑ b ∈ Finset.univ.erase a, (inner (va a) (va b)).re := by
              intro a
              rw [inner_finset_sum_right, Complex.re_sum,
                ← Finset.add_sum_erase _ _ (Finset.mem_univ a), normSq_eq_inner_re]
            simp_rw [hrow]
            rw [Finset.sum_add_distrib]
          have hoff_bound : -(∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (inner (va a) (va b)).re) ≤
              (1 / 2 : ℝ) * ∑ a : Fin m, normSq (va a) := by
            have h1 : -(∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (inner (va a) (va b)).re) ≤
                ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_le_sum fun a _ => ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_le_sum fun b hb => ?_
              have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
              calc -((inner (va a) (va b)).re) ≤ |(inner (va a) (va b)).re| := neg_le_abs _
                _ ≤ ‖inner (va a) (va b)‖ := Complex.abs_re_le_norm _
                _ ≤ (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) := hcross a b hab
            have h2 : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) ≤
                (1 / (2 * (K : ℝ))) * (∑ a : Fin m, vnorm (va a)) ^ 2 := by
              have hsub : ∀ a : Fin m,
                  ∑ b ∈ Finset.univ.erase a, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) ≤
                  ∑ b : Fin m, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) := by
                intro a
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a Finset.univ)
                  (fun b _ _ => mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
              calc ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b)
                  ≤ ∑ a : Fin m, ∑ b : Fin m, (1 / (2 * (K : ℝ))) * vnorm (va a) * vnorm (va b) :=
                    Finset.sum_le_sum fun a _ => hsub a
                _ = (1 / (2 * (K : ℝ))) * (∑ a : Fin m, vnorm (va a)) ^ 2 := by
                    rw [sq, Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun b _ => by ring
            have h3 : (∑ a : Fin m, vnorm (va a)) ^ 2 ≤ (m : ℝ) * ∑ a : Fin m, normSq (va a) := by
              have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun a => vnorm (va a))
              simp only [Finset.card_univ, Fintype.card_fin] at hcs
              have hsq : ∑ a : Fin m, vnorm (va a) ^ 2 = ∑ a : Fin m, normSq (va a) :=
                Finset.sum_congr rfl fun a _ => Real.sq_sqrt (normSq_nonneg (va a))
              rwa [hsq] at hcs
            have h4 : (1 / (2 * (K : ℝ))) * ((m : ℝ) * ∑ a : Fin m, normSq (va a)) ≤
                (1 / 2 : ℝ) * ∑ a : Fin m, normSq (va a) := by
              have hdiv : (1 / (2 * (K : ℝ))) * (m : ℝ) ≤ 1 / 2 := by
                rw [show (1 / (2 * (K : ℝ))) * (m : ℝ) = (m : ℝ) / (2 * (K : ℝ)) by ring,
                  div_le_iff₀ h2K_pos]
                linarith
              calc (1 / (2 * (K : ℝ))) * ((m : ℝ) * ∑ a : Fin m, normSq (va a))
                  = ((1 / (2 * (K : ℝ))) * (m : ℝ)) * ∑ a : Fin m, normSq (va a) := by ring
                _ ≤ (1 / 2 : ℝ) * ∑ a : Fin m, normSq (va a) :=
                    mul_le_mul_of_nonneg_right hdiv (Finset.sum_nonneg fun _ _ => normSq_nonneg _)
            exact le_trans h1 (le_trans h2 (le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) h4))
          linarith
        -- Step B3: Apply `lemma_3_1` to each `va a ∈ C a` and Cauchy-Schwarz!
        have hlam_sum : lamS v ≤ ∑ a : Fin m, lamS (va a) := by
          rw [hv_eq]; exact lamS_finset_sum_le Finset.univ va
        have hlam_a : ∀ a : Fin m, lamS (va a) ≤ (2 * (K : ℝ)) ^ r * vnorm (va a) := by
          intro a
          have h31 := lemma_3_1 (C a) (hCode a) (va a) (hva_mem a)
          have hda : (Module.finrank ℂ (C a) : ℝ) ≤ (2 * (K : ℝ)) ^ (2 * r) := by
            have hexp : 2 * ((I a).card - 1) ≤ 2 * r := by have := hlt a; omega
            exact le_trans (hDim a) (pow_le_pow_right₀ h2K_ge hexp)
          have hsq : lamS (va a) ^ 2 ≤ ((2 * (K : ℝ)) ^ r * vnorm (va a)) ^ 2 := by
            calc lamS (va a) ^ 2 ≤ (Module.finrank ℂ (C a) : ℝ) * normSq (va a) := h31
              _ ≤ (2 * (K : ℝ)) ^ (2 * r) * normSq (va a) :=
                  mul_le_mul_of_nonneg_right hda (normSq_nonneg _)
              _ = ((2 * (K : ℝ)) ^ r) ^ 2 * vnorm (va a) ^ 2 := by
                  unfold vnorm; rw [← pow_mul, mul_comm r 2, Real.sq_sqrt (normSq_nonneg _)]
              _ = ((2 * (K : ℝ)) ^ r * vnorm (va a)) ^ 2 := by ring
          rw [← Real.sqrt_sq (lamS_nonneg _),
            ← Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _) : 0 ≤ (2 * (K : ℝ)) ^ r * vnorm (va a))]
          exact Real.sqrt_le_sqrt hsq
        have hlam_le : lamS v ≤ (2 * (K : ℝ)) ^ r * ∑ a : Fin m, vnorm (va a) := by
          calc lamS v ≤ ∑ a : Fin m, lamS (va a) := hlam_sum
            _ ≤ ∑ a : Fin m, (2 * (K : ℝ)) ^ r * vnorm (va a) := Finset.sum_le_sum fun a _ => hlam_a a
            _ = (2 * (K : ℝ)) ^ r * ∑ a : Fin m, vnorm (va a) := (Finset.mul_sum _ _ _).symm
        have hcs : (∑ a : Fin m, vnorm (va a)) ^ 2 ≤ (m : ℝ) * ∑ a : Fin m, normSq (va a) := by
          have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun a => vnorm (va a))
          simp only [Finset.card_univ, Fintype.card_fin] at h1
          have hsq : ∑ a : Fin m, vnorm (va a) ^ 2 = ∑ a : Fin m, normSq (va a) :=
            Finset.sum_congr rfl fun a _ => Real.sq_sqrt (normSq_nonneg _)
          rwa [hsq] at h1
        have hpow_le : (2 * (K : ℝ)) ^ (2 * r) * (2 * (m : ℝ)) ≤ (2 * (K : ℝ)) ^ (4 * r) := by
          calc (2 * (K : ℝ)) ^ (2 * r) * (2 * (m : ℝ))
              ≤ (2 * (K : ℝ)) ^ (2 * r) * (2 * (K : ℝ)) := by gcongr
            _ = (2 * (K : ℝ)) ^ (2 * r + 1) := by rw [pow_succ]
            _ ≤ (2 * (K : ℝ)) ^ (4 * r) := pow_le_pow_right₀ h2K_ge (by omega)
        calc lamS v ^ 2
            ≤ ((2 * (K : ℝ)) ^ r * ∑ a : Fin m, vnorm (va a)) ^ 2 :=
              pow_le_pow_left₀ (lamS_nonneg v) hlam_le 2
          _ = (2 * (K : ℝ)) ^ (2 * r) * (∑ a : Fin m, vnorm (va a)) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm r 2]
          _ ≤ (2 * (K : ℝ)) ^ (2 * r) * ((m : ℝ) * ∑ a : Fin m, normSq (va a)) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = (2 * (K : ℝ)) ^ (2 * r) * (2 * (m : ℝ)) * ((1 / 2 : ℝ) * ∑ a : Fin m, normSq (va a)) := by ring
          _ ≤ (2 * (K : ℝ)) ^ (4 * r) * normSq v :=
              mul_le_mul hpow_le hnorm_lb (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => normSq_nonneg _)) (by positivity)
  -- Initialize singleton partition `I₀ i = {i}`, `C₀ i = dim-1 stabilizer code containing s i`!
  have hC₀_ex : ∀ i : Fin t, ∃ C : Submodule ℂ (QState n), IsStabilizerCode C ∧ s i ∈ C ∧ Module.finrank ℂ C = 1 :=
    fun i => stabilizerState_mem_dim1_code (s i) (hs i)
  let I₀ : Fin t → Finset (Fin t) := fun i => {i}
  let C₀ : Fin t → Submodule ℂ (QState n) := fun i => Classical.choose (hC₀_ex i)
  have hC₀ : ∀ i, IsStabilizerCode (C₀ i) ∧ s i ∈ C₀ i ∧ Module.finrank ℂ (C₀ i) = 1 :=
    fun i => Classical.choose_spec (hC₀_ex i)
  refine hind t I₀ C₀ ?_ ?_
  · refine ⟨fun i => Finset.singleton_nonempty i, ?_, fun i => ⟨i, Finset.mem_singleton_self i⟩,
      fun i => (hC₀ i).1, ?_, ?_⟩
    · intro a b hab; simp [I₀, hab]
    · intro a i hi; rw [Finset.mem_singleton.mp hi]; exact (hC₀ a).2.1
    · intro a; simp [I₀, (hC₀ a).2.2]
  · intro i; simp [I₀]; omega

theorem lemma_2_9 {n : ℕ} (g : Op n) (hg : IsSignedPauli g) (s : QState n)
    (hs : IsStabilizerState s) :
    pauliProj g *ᵥ s = 0 ∨
      ∃ (lam : ℂ) (t : QState n), IsStabilizerState t ∧ pauliProj g *ᵥ s = lam • t ∧
        ‖lam‖ ≤ 1 := by
  obtain ⟨U, hU, rfl⟩ := hs
  have hU_mem := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hU_mul : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU_mem
  have hg' : IsSignedPauli (Uᴴ * g * U) := isSignedPauli_conj hU hg
  have hproj_conj : pauliProj g *ᵥ (U *ᵥ zeroState n) =
      U *ᵥ (pauliProj (Uᴴ * g * U) *ᵥ zeroState n) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    simp only [pauliProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc, hU_mul]
  rw [hproj_conj]
  obtain ⟨⟨a, b⟩, hgab⟩ := hg'
  by_cases ha : a = 0
  · have hW0 : pauliW (a, b) *ᵥ zeroState n = zeroState n := by
      ext y
      simp only [Matrix.mulVec, dotProduct, zeroState]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [↓reduceIte, mul_one, pauliW, Matrix.of_apply, ha, Pi.zero_apply]
        simp_rw [sigma1_factor]
        simp only [zmod2_0_ne_1, decide_false, Bool.false_xor, Bool.and_false,
          ↓reduceIte, zmod2_val_0, zero_mul, pow_zero, one_mul]
        rw [prod_ite_eq_zero y (fun _ => false)]
        simp
      · intro x _ hx; rw [if_neg hx, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rcases hgab with hpos | hneg
    · left
      have h0 : pauliProj (Uᴴ * g * U) *ᵥ zeroState n = 0 := by
        rw [hpos, pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hW0, sub_self, smul_zero]
      rw [h0, Matrix.mulVec_zero]
    · right
      refine ⟨1, U *ᵥ zeroState n, ⟨U, hU, rfl⟩, ?_, by norm_num⟩
      have h1 : pauliProj (Uᴴ * g * U) *ᵥ zeroState n = zeroState n := by
        rw [hneg, pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.neg_mulVec, hW0, sub_neg_eq_add]
        ext y; simp; ring
      rw [h1, one_smul]
  · right
    have hi₀ : ∃ i₀ : Fin n, a i₀ = 1 := by
      by_contra hall; push Not at hall
      apply ha; ext i
      rcases zmod2_eq_0_or_1 (a i) with h0 | h1
      · exact h0
      · exact (hall i h1).elim
    rcases hi₀ with ⟨i₀, hi₀⟩
    let aB : Bits n := toBits a
    have haBi₀ : aB i₀ = true := by simp [aB, toBits, hi₀]
    have haB_ne0 : aB ≠ (fun _ => false) := by
      intro h; have := congrFun h i₀; rw [haBi₀] at this; exact Bool.noConfusion this
    let k : ℕ := ∑ i : Fin n, (a i).val * (b i).val
    have hW0 : pauliW (a, b) *ᵥ zeroState n =
        fun y => if y = aB then Complex.I ^ k else 0 := by
      ext y
      simp only [Matrix.mulVec, dotProduct, zeroState]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [↓reduceIte, mul_one, pauliW, Matrix.of_apply]
        simp_rw [sigma1_factor]
        simp only [Bool.and_false, Bool.xor_false]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hpe := prod_ite_eq_zero y aB (fun _ => (1 : ℂ))
        change (Complex.I ^ k * ∏ i : Fin n, if y i = aB i then (1 : ℂ) else 0) = _
        rw [hpe]; split_ifs with h <;> simp [k]
      · intro x _ hx; rw [if_neg hx, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let d : Fin 4 :=
      if Uᴴ * g * U = pauliW (a, b) then ⟨(k + 2) % 4, Nat.mod_lt _ (by omega)⟩
      else ⟨k % 4, Nat.mod_lt _ (by omega)⟩
    have hphase_eq : (if Uᴴ * g * U = pauliW (a, b) then -Complex.I ^ k else Complex.I ^ k) =
        Complex.I ^ d.val := by
      by_cases hpos : Uᴴ * g * U = pauliW (a, b)
      · rw [if_pos hpos]; simp only [d, if_pos hpos]
        rw [← I_pow_mod_four, pow_add, Complex.I_sq]; ring
      · rw [if_neg hpos]; simp only [d, if_neg hpos, ← I_pow_mod_four]
    let V : Op n := fanoutCNOT i₀ aB * (sGate i₀ d * hGate i₀)
    have hV_cliff : IsCliffordUnitary V :=
      isCliffordUnitary_mul (fanoutCNOT_isClifford i₀ aB)
        (isCliffordUnitary_mul (sGate_isClifford i₀ d) (hGate_isClifford i₀))
    let e0 : Bits n := Function.update (fun _ => false) i₀ true
    have hV_zero : V *ᵥ zeroState n = fun y =>
        if y = (fun _ => false) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
        else if y = aB then ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I ^ d.val
        else 0 := by
      have hH : hGate i₀ *ᵥ zeroState n = fun z =>
          if z = (fun _ => false) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
          else if z = e0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
          else 0 := by
        ext z
        simp only [Matrix.mulVec, dotProduct, zeroState]
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp only [↓reduceIte, mul_one, hGate, Matrix.of_apply]
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one]
          by_cases hz : ∀ j, j ≠ i₀ → z j = false
          · rw [if_pos hz]
            cases hz0 : z i₀
            · have hzf : z = (fun _ => false) := funext fun j => by
                by_cases hj : j = i₀; { subst hj; exact hz0 }; exact hz j hj
              rw [if_pos hzf]
            · have hze : z = e0 := funext fun j => by
                by_cases hj : j = i₀; { subst hj; simp [e0, hz0] }; simp [e0, hj, hz j hj]
              have hne : z ≠ (fun _ => false) := fun h => by
                have := congrFun h i₀; rw [hz0] at this; exact Bool.noConfusion this
              rw [if_neg hne, if_pos hze]
          · rw [if_neg hz]
            have h1 : z ≠ (fun _ => false) := fun h => hz fun j _ => congrFun h j
            have h2 : z ≠ e0 := fun h => hz fun j hj => by simpa [e0, hj] using congrFun h j
            rw [if_neg h1, if_neg h2]
        · intro x _ hx; rw [if_neg hx, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hSH : (sGate i₀ d * hGate i₀) *ᵥ zeroState n = fun z =>
          if z = (fun _ => false) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
          else if z = e0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I ^ d.val
          else 0 := by
        rw [← Matrix.mulVec_mulVec, hH]
        ext z
        simp only [Matrix.mulVec, dotProduct, sGate, Matrix.of_apply]
        rw [Finset.sum_eq_single z]
        · simp only [↓reduceIte]
          by_cases h0 : z = (fun _ => false)
          · subst h0; simp
          · by_cases h1 : z = e0
            · subst h1; simp [e0, mul_comm]
            · rw [if_neg h0, if_neg h1, mul_zero, if_neg h0, if_neg h1]
        · intro w _ hw; rw [if_neg (Ne.symm hw), zero_mul]
        · intro h; exact (h (Finset.mem_univ z)).elim
      have hfan0 : fanoutMap i₀ aB (fun _ => false) = (fun _ => false) := by
        ext j; by_cases hj : j = i₀ <;> simp [fanoutMap, hj]
      have hfane : fanoutMap i₀ aB e0 = aB := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [fanoutMap, e0, haBi₀]
        · simp [fanoutMap, e0, hj]
      change (fanoutCNOT i₀ aB * (sGate i₀ d * hGate i₀)) *ᵥ zeroState n = _
      rw [← Matrix.mulVec_mulVec, hSH]
      ext y
      simp only [Matrix.mulVec, dotProduct, fanoutCNOT, Matrix.of_apply]
      rw [Finset.sum_eq_single (fanoutMap i₀ aB y)]
      · rw [if_pos (fanoutMap_invol i₀ aB y).symm, one_mul]
        have hiff0 : fanoutMap i₀ aB y = (fun _ => false) ↔ y = (fun _ => false) := by
          constructor
          · intro h; rw [← fanoutMap_invol i₀ aB y, h, hfan0]
          · intro h; rw [h, hfan0]
        have hiffa : fanoutMap i₀ aB y = e0 ↔ y = aB := by
          constructor
          · intro h; rw [← fanoutMap_invol i₀ aB y, h, hfane]
          · intro h
            calc fanoutMap i₀ aB y = fanoutMap i₀ aB aB := by rw [h]
              _ = fanoutMap i₀ aB (fanoutMap i₀ aB e0) := by rw [hfane]
              _ = e0 := fanoutMap_invol i₀ aB e0
        by_cases h0 : y = (fun _ => false)
        · rw [if_pos (hiff0.mpr h0), if_pos h0]
        · rw [if_neg (mt hiff0.mp h0), if_neg h0]
          by_cases ha' : y = aB
          · rw [if_pos (hiffa.mpr ha'), if_pos ha']
          · rw [if_neg (mt hiffa.mp ha'), if_neg ha']
      · intro w _ hw
        rw [if_neg (fun h => hw (by rw [h, fanoutMap_invol])), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    refine ⟨((1 / Real.sqrt 2 : ℝ) : ℂ), (U * V) *ᵥ zeroState n,
      ⟨U * V, isCliffordUnitary_mul hU hV_cliff, rfl⟩, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
      congr 1
      rw [hV_zero]
      have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        push_cast
        have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          norm_cast; exact Real.mul_self_sqrt (by norm_num)
        field_simp; rw [sq]; exact h2.symm
      ext y
      simp only [pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, zeroState]
      have hg_eval : ((Uᴴ * g * U) *ᵥ zeroState n) y =
          if y = aB then (if Uᴴ * g * U = pauliW (a, b) then Complex.I ^ k else -Complex.I ^ k) else 0 := by
        rcases hgab with hpos | hneg
        · rw [if_pos hpos, hpos, hW0]
        · by_cases hpos : Uᴴ * g * U = pauliW (a, b)
          · exfalso
            have h2 : (2 : ℂ) • pauliW (a, b) = 0 := by
              have : pauliW (a, b) = -pauliW (a, b) := hpos.symm.trans hneg
              ext r c
              have hrc := congrArg (fun M : Op n => M r c) this
              simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hrc ⊢
              linear_combination hrc
            have h0 : pauliW (a, b) = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
            exact pauliW_ne_zero (a, b) h0
          · rw [if_neg hpos, hneg, Matrix.neg_mulVec, hW0]
            simp only [Pi.neg_apply]
            split_ifs <;> simp
      rw [hg_eval]
      by_cases hy0 : y = (fun _ => false)
      · have hya : y ≠ aB := by rw [hy0]; exact haB_ne0.symm
        rw [if_pos hy0, if_pos hy0, if_neg hya, sub_zero, hsq, mul_one]
      · by_cases hya : y = aB
        · rw [if_neg hy0, if_neg hy0, if_pos hya, if_pos hya, zero_sub, ← mul_assoc, hsq, ← hphase_eq]
          split_ifs <;> ring
        · rw [if_neg hy0, if_neg hy0, if_neg hya, if_neg hya, sub_self, mul_zero, mul_zero]
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.le_sqrt_of_sq_le (by norm_num)



/-! ### Elementary subadditivity and scaling of `lamS` -/


set_option maxHeartbeats 800000 in
/-- Lemma 3.4 (State block elimination; arXiv:2610.06819v1, p. 13). Let `v = ∑_{i=1}^t cᵢ sᵢ`
be a `t`-term stabilizer decomposition and `C` a stabilizer code of dimension at most `D`
containing at least `r` of the `sᵢ`. If every vector with at most `t - r` stabilizer summands
satisfies `Λ_S(w)² ≤ b ‖w‖²` (with `b ≥ 0`), then `Λ_S(v)² ≤ (D + 2b) ‖v‖²`. -/
theorem lemma_3_4 {n : ℕ} (D b : ℝ) (hb : 0 ≤ b) (r t : ℕ) (c : Fin t → ℂ)
    (s : Fin t → QState n) (hs : ∀ i, IsStabilizerState (s i)) (v : QState n)
    (hv : v = ∑ i, c i • s i) (C : Submodule ℂ (QState n)) (hC : IsStabilizerCode C)
    (hdim : (Module.finrank ℂ C : ℝ) ≤ D) (hcount : r ≤ countIn s C)
    (hrec : ∀ m : ℕ, m ≤ t - r → ∀ (c' : Fin m → ℂ) (s' : Fin m → QState n),
      (∀ j, IsStabilizerState (s' j)) →
      lamS (∑ j, c' j • s' j) ^ 2 ≤ b * normSq (∑ j, c' j • s' j)) :
    lamS v ^ 2 ≤ (D + 2 * b) * normSq v := by
  classical
  have hD0 : 0 ≤ D := le_trans (Nat.cast_nonneg _) hdim
  obtain ⟨H, hH, rfl⟩ := hC
  obtain ⟨h1H, hmulH, hspH, hcommH, hneg1H⟩ := hH
  -- Diagonalize a ZMod 2 basis of H using `lemma_2_4(3)` (same setup as `lemma_3_1`)
  let P : Submodule (ZMod 2) (PBar n) :=
    { carrier := {p | ∃ g ∈ H, g = pauliW p ∨ g = -pauliW p}
      zero_mem' := ⟨1, h1H, Or.inl pauliW_zero_eq_one.symm⟩
      add_mem' := by
        rintro p₁ p₂ ⟨g₁, hg₁H, hg₁⟩ ⟨g₂, hg₂H, hg₂⟩
        refine ⟨g₁ * g₂, hmulH g₁ hg₁H g₂ hg₂H, ?_⟩
        obtain ⟨q, hq⟩ := hspH (g₁ * g₂) (hmulH g₁ hg₁H g₂ hg₂H)
        obtain ⟨e, he⟩ := pauliW_mul_exists p₁ p₂
        have hq_eq : q = p₁ + p₂ := by
          have hmul_c : ∃ d : Fin 4, g₁ * g₂ = Complex.I ^ d.val • pauliW (p₁ + p₂) := by
            rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
            · exact ⟨e, he⟩
            · exact ⟨⟨(e.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, by
                rw [Matrix.mul_neg, he, ← neg_smul, ← I_pow_mod_four, pow_add, Complex.I_sq]; ring_nf⟩
            · exact ⟨⟨(e.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, by
                rw [Matrix.neg_mul, he, ← neg_smul, ← I_pow_mod_four, pow_add, Complex.I_sq]; ring_nf⟩
            · exact ⟨e, by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, he]⟩
          obtain ⟨d, hd⟩ := hmul_c
          rcases hq with hpos | hneg
          · exact pauliW_eq_smul_iff 0 d q (p₁ + p₂) (by simpa [hpos] using hd)
          · exact pauliW_eq_smul_iff 2 d q (p₁ + p₂) (by
              have : Complex.I ^ (2 : Fin 4).val • pauliW q = -pauliW q := by
                show Complex.I ^ 2 • pauliW q = -pauliW q; rw [Complex.I_sq, neg_one_smul]
              rw [this, ← hneg, hd])
        rwa [hq_eq] at hq
      smul_mem' := by
        rintro a p ⟨g, hgH, hg⟩
        rcases zmod2_eq_0_or_1 a with rfl | rfl
        · simpa using (⟨1, h1H, Or.inl pauliW_zero_eq_one.symm⟩ : ∃ g ∈ H, g = pauliW 0 ∨ g = -pauliW 0)
        · simpa using (⟨g, hgH, hg⟩ : ∃ g ∈ H, g = pauliW p ∨ g = -pauliW p) }
  let k : ℕ := Module.finrank (ZMod 2) P
  let bas : Module.Basis (Fin k) (ZMod 2) P := Module.finBasis (ZMod 2) P
  let p : Fin k → PBar n := fun i => (bas i).1
  have hlin : LinearIndependent (ZMod 2) p := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hP0 : (∑ i : Fin k, a i • bas i) = 0 := by
      apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]; exact ha
    exact Fintype.linearIndependent_iff.mp bas.linearIndependent a hP0
  let g : Fin k → Op n := fun i => Classical.choose (bas i).2
  have hgH : ∀ i, g i ∈ H := fun i => (Classical.choose_spec (bas i).2).1
  have hgp : ∀ i, g i = pauliW (p i) ∨ g i = -pauliW (p i) := fun i => (Classical.choose_spec (bas i).2).2
  obtain ⟨U, hU, σ, hσ, hUg⟩ := (lemma_2_4 n).2.2 H ⟨h1H, hmulH, hspH, hcommH, hneg1H⟩ k g p hgH hgp hlin
  have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hU2 : U * Uᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU.1
  -- Ordered product `Helem a = ∏_{i : Fin k} (if a i then g i else 1)` via `List.finRange k` (no commutativity class needed!)
  let HelemAux : (Fin k → Bool) → List (Fin k) → Op n := fun a l =>
    l.foldr (fun i acc => (if a i then g i else 1) * acc) 1
  let Helem : (Fin k → Bool) → Op n := fun a => HelemAux a (List.finRange k)
  have hHelem_mem : ∀ (a : Fin k → Bool) (l : List (Fin k)), HelemAux a l ∈ H := by
    intro a l; induction l with
    | nil => exact h1H
    | cons i tl ih =>
      simp only [HelemAux, List.foldr_cons]
      split_ifs
      · exact hmulH (g i) (hgH i) _ ih
      · rw [Matrix.one_mul]; exact ih
  have hHelem_H : ∀ a : Fin k → Bool, Helem a ∈ H := fun a => hHelem_mem a _
  -- Action of `U * Helem a * Uᴴ` on any vector `w`!
  have hU_Helem_mulVec : ∀ (a : Fin k → Bool) (l : List (Fin k)) (w : QState n) (x : Bits n),
      ((U * HelemAux a l * Uᴴ) *ᵥ w) x =
        (l.map (fun i => if a i && x (σ i) then (-1 : ℂ) else 1)).prod * w x := by
    intro a l
    induction l with
    | nil =>
      intro w x
      simp only [HelemAux, List.foldr_nil, Matrix.mul_one, hU2, Matrix.one_mulVec, List.map_nil, List.prod_nil, one_mul]
    | cons i tl ih =>
      intro w x
      simp only [HelemAux, List.foldr_cons, List.map_cons, List.prod_cons]
      have hsplit : U * ((if a i then g i else 1) * HelemAux a tl) * Uᴴ =
          (U * (if a i then g i else 1) * Uᴴ) * (U * HelemAux a tl * Uᴴ) := by
        calc U * ((if a i then g i else 1) * HelemAux a tl) * Uᴴ
            = U * (if a i then g i else 1) * (1 * (HelemAux a tl * Uᴴ)) := by simp [Matrix.mul_assoc]
          _ = U * (if a i then g i else 1) * ((Uᴴ * U) * (HelemAux a tl * Uᴴ)) := by rw [hU1]
          _ = (U * (if a i then g i else 1) * Uᴴ) * (U * HelemAux a tl * Uᴴ) := by simp [Matrix.mul_assoc]
      rw [hsplit, ← Matrix.mulVec_mulVec]
      cases hai : a i
      · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, hU2, Matrix.one_mulVec,
          Bool.false_and, one_mul]
        exact ih w x
      · simp only [↓reduceIte, hUg i, Bool.true_and]
        rw [pauliW_zSingle_mulVec, ih w x, mul_assoc]
  -- Support set `B = {x : Bits n | ∀ i : Fin k, x (σ i) = false}`
  let B : Finset (Bits n) := Finset.univ.filter fun x => ∀ i : Fin k, x (σ i) = false
  -- Character value `chi a x = ∏ i : Fin k, (if a i && x (σ i) then (-1 : ℂ) else 1)`
  let chi : (Fin k → Bool) → Bits n → ℂ := fun a x =>
    ∏ i : Fin k, if a i && x (σ i) then (-1 : ℂ) else 1
  have hfr : (Finset.univ : Finset (Fin k)).val = (List.finRange k : Multiset (Fin k)) :=
    (Multiset.Nodup.ext (Finset.univ : Finset (Fin k)).nodup (Multiset.coe_nodup.mpr (List.nodup_finRange k))).mpr (fun i => by simp)
  have hU_Helem_chi : ∀ (a : Fin k → Bool) (w : QState n) (x : Bits n),
      ((U * Helem a * Uᴴ) *ᵥ w) x = chi a x * w x := by
    intro a w x
    rw [hU_Helem_mulVec]
    congr 1
  -- Character orthogonality: `∑ a : Fin k → Bool, chi a x = if x ∈ B then (2 : ℂ)^k else 0`
  have hchi_sum : ∀ x : Bits n, (∑ a : Fin k → Bool, chi a x) = if x ∈ B then (2 : ℂ) ^ k else 0 := by
    intro x
    have hfac : (∑ a : Fin k → Bool, chi a x) =
        ∏ i : Fin k, ∑ b0 : Bool, (if b0 && x (σ i) then (-1 : ℂ) else 1) := by
      exact (Fintype.prod_sum (fun (i : Fin k) (b0 : Bool) => if b0 && x (σ i) then (-1 : ℂ) else 1)).symm
    rw [hfac]
    by_cases hxB : x ∈ B
    · rw [if_pos hxB]
      have h1 : ∀ i : Fin k, (∑ b0 : Bool, if b0 && x (σ i) then (-1 : ℂ) else 1) = 2 := by
        intro i
        have hxi : x (σ i) = false := (Finset.mem_filter.mp hxB).2 i
        simp [hxi]
      simp_rw [h1]; simp
    · rw [if_neg hxB]
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hxB
      obtain ⟨i, hi⟩ := hxB
      have hxi : x (σ i) = true := by cases h' : x (σ i) <;> simp_all
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hxi]
  -- Define `v_C = P_C *ᵥ v` and `v_perp = (1 - P_C) *ᵥ v` directly via `Helem`!
  let PC : Op n := ((1 : ℂ) / (2 : ℂ) ^ k) • ∑ a : Fin k → Bool, Helem a
  let vC : QState n := PC *ᵥ v
  let vP : QState n := (1 - PC) *ᵥ v
  have hv_split : v = vC + vP := by
    dsimp only [vC, vP]; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  -- Compute `(U *ᵥ vC) x` and `(U *ᵥ vP) x`
  have hUvC : ∀ x : Bits n, (U *ᵥ vC) x = if x ∈ B then (U *ᵥ v) x else 0 := by
    intro x
    have h1 : U *ᵥ vC = ((1 : ℂ) / (2 : ℂ) ^ k) • ∑ a : Fin k → Bool, (U * Helem a * Uᴴ) *ᵥ (U *ᵥ v) := by
      dsimp only [vC, PC]
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.sum_mulVec, Matrix.mulVec_sum]
      congr 1; apply Finset.sum_congr rfl; intro a _
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      calc U * Helem a = U * Helem a * (Uᴴ * U) := by rw [hU1, Matrix.mul_one]
        _ = U * Helem a * Uᴴ * U := by simp [Matrix.mul_assoc]
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hU_Helem_chi, ← Finset.sum_mul, hchi_sum]
    have h2nz : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    by_cases hxB : x ∈ B
    · rw [if_pos hxB, if_pos hxB]; field_simp [h2nz]
    · rw [if_neg hxB, if_neg hxB, zero_mul, mul_zero]
  have hUvP : ∀ x : Bits n, (U *ᵥ vP) x = if x ∈ B then 0 else (U *ᵥ v) x := by
    intro x
    have h1 : U *ᵥ v = U *ᵥ vC + U *ᵥ vP := by rw [← Matrix.mulVec_add, ← hv_split]
    have hx := congrFun h1 x
    simp only [Pi.add_apply, hUvC x] at hx
    by_cases hxB : x ∈ B
    · rw [if_pos hxB] at hx ⊢; linear_combination -hx
    · rw [if_neg hxB, zero_add] at hx; rw [if_neg hxB]; exact hx.symm
  -- 1. `vC ∈ fixedSpace H`!
  have hvC_mem : vC ∈ fixedSpace H := by
    -- Suffices to show `g i *ᵥ vC = vC` for every `i`, then same `lemma_3_1` generator closure?
    -- EVEN SIMPLER: prove `h *ᵥ vC = vC` for ANY `h ∈ H` using `h * PC = PC`?
    -- Better: for ANY `h ∈ H`, `h ∈ H` is `Helem a` for some `a`, and `U * Helem a * Uᴴ *ᵥ (U *ᵥ vC) = U *ᵥ vC` since `chi a x = 1` on `B`!
    rw [mem_fixedSpace_iff]; intro h hhH
    obtain ⟨q, hq⟩ := hspH h hhH
    have hqP : q ∈ P := ⟨h, hhH, hq⟩
    let coef : Fin k → ZMod 2 := bas.repr ⟨q, hqP⟩
    let a : Fin k → Bool := fun i => decide (coef i = 1)
    -- Show `Helem a` has the same class `q`, hence `h = Helem a` (since `-1 ∉ H`)!
    have hclass : ∀ (l : List (Fin k)), ∃ d : Fin 4,
        HelemAux a l = Complex.I ^ d.val • pauliW ((l.map fun i => coef i • p i).sum) := by
      intro l; induction l with
      | nil => exact ⟨0, by simp [HelemAux, pauliW_zero_eq_one]⟩
      | cons i tl ih =>
        obtain ⟨d, hd⟩ := ih
        have hstep : HelemAux a (i :: tl) = (if a i then g i else 1) * HelemAux a tl := rfl
        rw [hstep, List.map_cons, List.sum_cons]
        rcases zmod2_eq_0_or_1 (coef i) with h0 | h1
        · have haf : a i = false := by simp [a, h0]
          rw [haf, if_neg Bool.false_ne_true, Matrix.one_mul, h0, zero_smul, zero_add]
          exact ⟨d, hd⟩
        · have hat : a i = true := by simp [a, h1]
          rw [hat, if_pos rfl, h1, one_smul]
          obtain ⟨e, he⟩ := pauliW_mul_exists (p i) (List.sum (List.map (fun i => coef i • p i) tl))
          rcases hgp i with hgi | hgi
          · refine ⟨⟨(d.val + e.val) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
            rw [hgi, hd, Matrix.mul_smul, he, smul_smul, ← pow_add, I_pow_mod_four]
          · refine ⟨⟨(d.val + e.val + 2) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
            rw [hgi, hd, Matrix.neg_mul, Matrix.mul_smul, he, smul_smul, ← neg_smul]
            congr 1; rw [← I_pow_mod_four, pow_add, pow_add, Complex.I_sq]; ring
    obtain ⟨d, hd⟩ := hclass (List.finRange k)
    have hsum_q : ((List.finRange k).map fun i => coef i • p i).sum = q := by
      have hrepr := bas.sum_repr ⟨q, hqP⟩
      have hval := congrArg Subtype.val hrepr
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      have hlist : ((List.finRange k).map fun i => coef i • p i).sum = ∑ i : Fin k, coef i • p i := by
        change ((List.finRange k).map _).sum = _
        rw [← Multiset.sum_coe, ← Multiset.map_coe, ← hfr]; rfl
      rw [hlist]; exact hval
    rw [hsum_q] at hd
    change Helem a = Complex.I ^ d.val • pauliW q at hd
    obtain ⟨q', hq'⟩ := hspH (Helem a) (hHelem_H a)
    have hq'_eq : q' = q := by
      rcases hq' with hpos | hneg
      · exact pauliW_eq_smul_iff 0 d q' q (by simpa [hpos] using hd)
      · exact pauliW_eq_smul_iff 2 d q' q (by
          have : Complex.I ^ (2 : Fin 4).val • pauliW q' = -pauliW q' := by
            show Complex.I ^ 2 • pauliW q' = -pauliW q'; rw [Complex.I_sq, neg_one_smul]
          rw [this, ← hneg, hd])
    rw [hq'_eq] at hq'
    have hh_eq : h = Helem a := by
      rcases hq with h1 | h1 <;> rcases hq' with h2 | h2
      · rw [h1, h2]
      · exfalso; apply hneg1H
        have hm : h * Helem a = -1 := by rw [h1, h2, Matrix.mul_neg, pauliW_mul_self]
        rw [← hm]; exact hmulH h hhH (Helem a) (hHelem_H a)
      · exfalso; apply hneg1H
        have hm : h * Helem a = -1 := by rw [h1, h2, Matrix.neg_mul, pauliW_mul_self]
        rw [← hm]; exact hmulH h hhH (Helem a) (hHelem_H a)
      · rw [h1, h2]
    rw [hh_eq]
    -- Show `U *ᵥ (Helem a *ᵥ vC) = U *ᵥ vC`, then multiply by `Uᴴ`!
    have hfixU : U *ᵥ (Helem a *ᵥ vC) = U *ᵥ vC := by
      have hmat : U * Helem a = U * Helem a * Uᴴ * U := by
        calc U * Helem a = U * Helem a * (Uᴴ * U) := by rw [hU1, Matrix.mul_one]
          _ = U * Helem a * Uᴴ * U := by simp [Matrix.mul_assoc]
      have h1 : U *ᵥ (Helem a *ᵥ vC) = (U * Helem a * Uᴴ) *ᵥ (U *ᵥ vC) := by
        rw [Matrix.mulVec_mulVec vC U (Helem a), Matrix.mulVec_mulVec vC (U * Helem a * Uᴴ) U]; conv_lhs => rw [hmat]
      rw [h1]; ext x; rw [hU_Helem_chi, hUvC x]
      by_cases hxB : x ∈ B
      · rw [if_pos hxB]
        have hchi1 : chi a x = 1 := by
          apply Finset.prod_eq_one; intro i _
          have hxi : x (σ i) = false := (Finset.mem_filter.mp hxB).2 i
          simp [hxi]
        rw [hchi1, one_mul]
      · rw [if_neg hxB, mul_zero]
    have hinv : ∀ w : QState n, Uᴴ *ᵥ (U *ᵥ w) = w := fun w => by rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
    calc Helem a *ᵥ vC = Uᴴ *ᵥ (U *ᵥ (Helem a *ᵥ vC)) := (hinv _).symm
      _ = Uᴴ *ᵥ (U *ᵥ vC) := by rw [hfixU]
      _ = vC := hinv vC
  -- 2. Pythagorean theorem: `normSq v = normSq vC + normSq vP`
  have hpyth : normSq v = normSq vC + normSq vP := by
    rw [← normSq_unitary_mulVec hU.1 v, ← normSq_unitary_mulVec hU.1 vC, ← normSq_unitary_mulVec hU.1 vP]
    unfold normSq
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [hUvC x, hUvP x]
    by_cases hxB : x ∈ B <;> simp [hxB]
  -- 3. Bound `lamS vC ^ 2 ≤ D * normSq vC` via `lemma_3_1`!
  have hvC_bound : lamS vC ^ 2 ≤ D * normSq vC := by
    have h31 := lemma_3_1 (fixedSpace H) ⟨H, ⟨h1H, hmulH, hspH, hcommH, hneg1H⟩, rfl⟩ vC hvC_mem
    exact h31.trans (mul_le_mul_of_nonneg_right hdim (normSq_nonneg vC))
  -- 4. Express `vP` as average of `pauliProj (Helem a) *ᵥ v`!
  have hvP_avg : vP = ((2 : ℂ) / (2 : ℂ) ^ k) • ∑ a : Fin k → Bool, pauliProj (Helem a) *ᵥ v := by
    dsimp only [vP, PC]
    have hcard_bool : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
      simp [Fintype.card_fun]
    have hmat : 1 - ((1 : ℂ) / (2 : ℂ) ^ k) • ∑ a : Fin k → Bool, Helem a =
        ((2 : ℂ) / (2 : ℂ) ^ k) • ∑ a : Fin k → Bool, pauliProj (Helem a) := by
      have h2nz : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
      simp only [pauliProj, ← Finset.smul_sum, smul_smul, Finset.sum_sub_distrib, Finset.sum_const, hcard_bool]
      rw [← Nat.cast_smul_eq_nsmul ℂ (2 ^ k) (1 : Op n), Nat.cast_pow, Nat.cast_ofNat, smul_sub, smul_smul]
      have hc1 : (2 : ℂ) / (2 : ℂ) ^ k * (1 / 2) = 1 / (2 : ℂ) ^ k := by field_simp [h2nz]
      have hc2 : (1 : ℂ) / (2 : ℂ) ^ k * (2 : ℂ) ^ k = 1 := by field_simp [h2nz]
      rw [hc1, hc2, one_smul]
    rw [hmat, Matrix.smul_mulVec, Matrix.sum_mulVec]
  -- 5. Exact norm sum: `∑ a, normSq (pauliProj (Helem a) *ᵥ v) = ((2 : ℝ)^k / 2) * normSq vP`
  have hnorm_sum : (∑ a : Fin k → Bool, normSq (pauliProj (Helem a) *ᵥ v)) = ((2 : ℝ) ^ k / 2) * normSq vP := by
    have hterm : ∀ a : Fin k → Bool, normSq (pauliProj (Helem a) *ᵥ v) =
        ∑ x : Bits n, ((1 - (chi a x).re) / 2) * ‖(U *ᵥ v) x‖ ^ 2 := by
      intro a
      rw [← normSq_unitary_mulVec hU.1 (pauliProj (Helem a) *ᵥ v)]
      unfold normSq; apply Finset.sum_congr rfl; intro x _
      have hUproj : (U *ᵥ (pauliProj (Helem a) *ᵥ v)) x = ((1 - chi a x) / 2) * (U *ᵥ v) x := by
        have h1 : U *ᵥ (pauliProj (Helem a) *ᵥ v) =
            (1 / 2 : ℂ) • (U *ᵥ v - (U * Helem a * Uᴴ) *ᵥ (U *ᵥ v)) := by
          simp only [pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_smul, Matrix.mulVec_sub]
          congr 2
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
          calc U * Helem a = U * Helem a * (Uᴴ * U) := by rw [hU1, Matrix.mul_one]
            _ = U * Helem a * Uᴴ * U := by simp [Matrix.mul_assoc]
        rw [h1]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hU_Helem_chi]
        ring
      rw [hUproj, norm_mul, mul_pow]
      have hchi_pm : chi a x = 1 ∨ chi a x = -1 := by
        have : ∀ A : Finset (Fin k), (∏ i ∈ A, if a i && x (σ i) then (-1 : ℂ) else 1) = 1 ∨
            (∏ i ∈ A, if a i && x (σ i) then (-1 : ℂ) else 1) = -1 := by
          intro A; induction A using Finset.induction_on with
          | empty => left; simp
          | insert i A hi ih =>
            rw [Finset.prod_insert hi]
            rcases ih with h | h <;> (rw [h]; cases a i <;> cases x (σ i) <;> simp)
        exact this Finset.univ
      rcases hchi_pm with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    simp_rw [hterm]
    rw [Finset.sum_comm, ← normSq_unitary_mulVec hU.1 vP]
    unfold normSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_mul, hUvP x]
    have hsum_re : (∑ a : Fin k → Bool, (chi a x).re) = if x ∈ B then (2 : ℝ) ^ k else 0 := by
      have h1 := congrArg Complex.re (hchi_sum x)
      rw [Complex.re_sum] at h1
      by_cases hxB : x ∈ B
      · rw [if_pos hxB] at h1 ⊢
        have hr : ((2 : ℂ) ^ k).re = (2 : ℝ) ^ k := by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
        rwa [hr] at h1
      · rw [if_neg hxB] at h1 ⊢; simpa using h1
    have hcard_bool : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp [Fintype.card_fun]
    have hsum_coef : (∑ a : Fin k → Bool, (1 - (chi a x).re) / 2) = if x ∈ B then 0 else (2 : ℝ) ^ k / 2 := by
      simp_rw [sub_div, Finset.sum_sub_distrib, Finset.sum_const, hcard_bool, nsmul_eq_mul,
        ← Finset.sum_div, hsum_re]
      by_cases hxB : x ∈ B
      · rw [if_pos hxB, if_pos hxB]; push_cast; ring
      · rw [if_neg hxB, if_neg hxB]; push_cast; ring
    rw [hsum_coef]
    by_cases hxB : x ∈ B <;> simp [hxB]
  -- 6. For every `a`, `pauliProj (Helem a) *ᵥ v` has at most `t - r` stabilizer summands -> `lamS ^ 2 ≤ b * normSq`!
  have hproj_bound : ∀ a : Fin k → Bool,
      lamS (pauliProj (Helem a) *ᵥ v) ^ 2 ≤ b * normSq (pauliProj (Helem a) *ᵥ v) := by
    intro a
    let Iout : Finset (Fin t) := Finset.univ.filter fun i => s i ∉ fixedSpace H
    have hIout_card : Iout.card ≤ t - r := by
      have hsum_card : (Finset.univ.filter fun i : Fin t => s i ∈ fixedSpace H).card + Iout.card = t := by
        simpa [Iout] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
          (p := fun i => s i ∈ fixedSpace H)
      have hcnt : r ≤ (Finset.univ.filter fun i : Fin t => s i ∈ fixedSpace H).card := hcount
      omega
    have hv_out : pauliProj (Helem a) *ᵥ v = ∑ i ∈ Iout, c i • (pauliProj (Helem a) *ᵥ s i) := by
      rw [hv, Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul]
      symm; apply Finset.sum_subset (Finset.subset_univ Iout)
      intro i _ hi
      simp only [Iout, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      have hfix : Helem a *ᵥ s i = s i := (mem_fixedSpace_iff H (s i)).mp hi (Helem a) (hHelem_H a)
      rw [pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self, smul_zero, smul_zero]
    -- Apply `lemma_2_9` to each `i ∈ Iout` to write `pauliProj (Helem a) *ᵥ s i = lam i • t' i`
    have hpost : ∀ i : Fin t, ∃ (lam : ℂ) (t' : QState n),
        IsStabilizerState t' ∧ pauliProj (Helem a) *ᵥ s i = lam • t' := by
      intro i
      rcases lemma_2_9 (Helem a) (hspH _ (hHelem_H a)) (s i) (hs i) with h0 | ⟨lam, t', ht', heq, _⟩
      · exact ⟨0, zeroState n, zeroState_isStabilizerState n, by rw [h0, zero_smul]⟩
      · exact ⟨lam, t', ht', heq⟩
    let lam_i : Fin t → ℂ := fun i => Classical.choose (hpost i)
    let t_i : Fin t → QState n := fun i => Classical.choose (Classical.choose_spec (hpost i))
    have ht_stab : ∀ i, IsStabilizerState (t_i i) := fun i => (Classical.choose_spec (Classical.choose_spec (hpost i))).1
    have ht_eq : ∀ i, pauliProj (Helem a) *ᵥ s i = lam_i i • t_i i := fun i =>
      (Classical.choose_spec (Classical.choose_spec (hpost i))).2
    let eOut : Iout ≃ Fin Iout.card := Fintype.equivFinOfCardEq (Fintype.card_coe Iout)
    let c' : Fin Iout.card → ℂ := fun j => c (eOut.symm j).1 * lam_i (eOut.symm j).1
    let s' : Fin Iout.card → QState n := fun j => t_i (eOut.symm j).1
    have hdecomp : pauliProj (Helem a) *ᵥ v = ∑ j : Fin Iout.card, c' j • s' j := by
      rw [hv_out, ← Finset.sum_attach Iout (fun i => c i • (pauliProj (Helem a) *ᵥ s i))]
      have h1 : (∑ x ∈ Iout.attach, c x.1 • (pauliProj (Helem a) *ᵥ s x.1)) =
          ∑ x : Iout, (c x.1 * lam_i x.1) • t_i x.1 := by
        apply Finset.sum_congr rfl; intro x _; rw [ht_eq x.1, smul_smul]
      rw [h1]
      exact (Fintype.sum_equiv eOut.symm (fun j => c' j • s' j) (fun x : Iout => (c x.1 * lam_i x.1) • t_i x.1)
        (fun j => rfl)).symm
    rw [hdecomp]
    exact hrec Iout.card hIout_card c' s' (fun j => ht_stab _)
  -- 7. Bound `lamS vP ^ 2 ≤ 2 * b * normSq vP` via Cauchy-Schwarz over `a : Fin k → Bool`!
  have hvP_bound : lamS vP ^ 2 ≤ (2 * b) * normSq vP := by
    have hlamP : lamS vP ≤ (2 / (2 : ℝ) ^ k) * ∑ a : Fin k → Bool, lamS (pauliProj (Helem a) *ᵥ v) := by
      rw [hvP_avg]
      have h1 := lamS_smul_le ((2 : ℂ) / (2 : ℂ) ^ k) (∑ a : Fin k → Bool, pauliProj (Helem a) *ᵥ v)
      have h2 := lamS_finset_sum_le (Finset.univ : Finset (Fin k → Bool)) (fun a => pauliProj (Helem a) *ᵥ v)
      have hnorm_c : ‖(2 : ℂ) / (2 : ℂ) ^ k‖ = 2 / (2 : ℝ) ^ k := by
        rw [norm_div, norm_pow]; norm_num
      rw [hnorm_c] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hcard_bool : ((Finset.univ : Finset (Fin k → Bool)).card : ℝ) = (2 : ℝ) ^ k := by
      simp [Fintype.card_fun]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc lamS vP ^ 2
        ≤ ((2 / (2 : ℝ) ^ k) * ∑ a : Fin k → Bool, lamS (pauliProj (Helem a) *ᵥ v)) ^ 2 :=
            pow_le_pow_left₀ (lamS_nonneg vP) hlamP 2
      _ = (2 / (2 : ℝ) ^ k) ^ 2 * (∑ a : Fin k → Bool, lamS (pauliProj (Helem a) *ᵥ v)) ^ 2 := by ring
      _ ≤ (2 / (2 : ℝ) ^ k) ^ 2 * (((Finset.univ : Finset (Fin k → Bool)).card : ℝ) *
            ∑ a : Fin k → Bool, lamS (pauliProj (Helem a) *ᵥ v) ^ 2) :=
            mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
      _ ≤ (2 / (2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k * ∑ a : Fin k → Bool, b * normSq (pauliProj (Helem a) *ᵥ v)) := by
            rw [hcard_bool]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hproj_bound a) (le_of_lt h2pos))
              (sq_nonneg _)
      _ = (2 / (2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k * (b * (((2 : ℝ) ^ k / 2) * normSq vP))) := by
            rw [← Finset.mul_sum, hnorm_sum]
      _ = (2 * b) * normSq vP := by field_simp [ne_of_gt h2pos]
  -- 8. Finale: `lamS v ≤ lamS vC + lamS vP` and 2-term Cauchy-Schwarz!
  have htri : lamS v ≤ lamS vC + lamS vP := by
    conv_lhs => rw [hv_split]
    exact lamS_add_le vC vP
  have hcs2 : (lamS vC + lamS vP) ^ 2 ≤ (D + 2 * b) * (normSq vC + normSq vP) := by
    have h1 : lamS vC ≤ Real.sqrt (D * normSq vC) := by
      rw [← Real.sqrt_sq (lamS_nonneg vC)]; exact Real.sqrt_le_sqrt hvC_bound
    have h2 : lamS vP ≤ Real.sqrt ((2 * b) * normSq vP) := by
      rw [← Real.sqrt_sq (lamS_nonneg vP)]; exact Real.sqrt_le_sqrt hvP_bound
    have hsum_le : lamS vC + lamS vP ≤ Real.sqrt D * Real.sqrt (normSq vC) + Real.sqrt (2 * b) * Real.sqrt (normSq vP) := by
      rw [Real.sqrt_mul hD0] at h1; rw [Real.sqrt_mul (by linarith)] at h2; linarith
    have hsq1 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
    have hsq2 : Real.sqrt (2 * b) ^ 2 = 2 * b := Real.sq_sqrt (by linarith)
    have hsq3 : Real.sqrt (normSq vC) ^ 2 = normSq vC := Real.sq_sqrt (normSq_nonneg vC)
    have hsq4 : Real.sqrt (normSq vP) ^ 2 = normSq vP := Real.sq_sqrt (normSq_nonneg vP)
    have hdiff := sq_nonneg (Real.sqrt D * Real.sqrt (normSq vP) - Real.sqrt (2 * b) * Real.sqrt (normSq vC))
    calc (lamS vC + lamS vP) ^ 2
        ≤ (Real.sqrt D * Real.sqrt (normSq vC) + Real.sqrt (2 * b) * Real.sqrt (normSq vP)) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg (lamS_nonneg vC) (lamS_nonneg vP)) hsum_le 2
      _ ≤ (Real.sqrt D ^ 2 + Real.sqrt (2 * b) ^ 2) * (Real.sqrt (normSq vC) ^ 2 + Real.sqrt (normSq vP) ^ 2) := by
            nlinarith [hdiff]
      _ = (D + 2 * b) * (normSq vC + normSq vP) := by rw [hsq1, hsq2, hsq3, hsq4]
  calc lamS v ^ 2
      ≤ (lamS vC + lamS vP) ^ 2 := pow_le_pow_left₀ (lamS_nonneg v) htri 2
    _ ≤ (D + 2 * b) * (normSq vC + normSq vP) := hcs2
    _ = (D + 2 * b) * normSq v := by rw [hpyth]




-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Complete proofs of `StabExtentRank.theorem_3_5` (462b9c26), `StabExtentRank.corollary_3_6` (c5d980dd),
-- and `StabExtentRank.theorem_1_1` (41688f8a; Sinha–Lovitz arXiv:2610.06819v1 Main Theorem 1.1).



private lemma exists_stab_decomp_of_stabRank_le {n k : ℕ} (v : QState n) (hv : stabRank v ≤ k) :
    ∃ (t : ℕ) (ht : t ≤ k) (c : Fin t → ℂ) (s : Fin t → QState n),
      (∀ i, IsStabilizerState (s i)) ∧ v = ∑ i, c i • s i := by
  have hne : {r : ℕ | ∃ (c : Fin r → ℂ) (φ : Fin r → QState n),
      (∀ j, IsStabilizerState (φ j)) ∧ ∀ x, v x = ∑ j, c j * φ j x}.Nonempty := by
    obtain ⟨_, m, c, s, hs, hveq, _⟩ := lamS_set_nonempty v
    refine ⟨m, c, s, hs, fun x => ?_⟩
    rw [hveq]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨c, s, hs, hvx⟩ := Nat.sInf_mem hne
  refine ⟨stabRank v, hv, c, s, hs, ?_⟩
  ext x
  rw [hvx x]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

private lemma lamS_sq_le_two_pow_sub_one {n : ℕ} :
    ∀ (t : ℕ) (c : Fin t → ℂ) (s : Fin t → QState n),
      (∀ i, IsStabilizerState (s i)) →
      lamS (∑ i, c i • s i) ^ 2 ≤ ((2 : ℝ) ^ t - 1) * normSq (∑ i, c i • s i) := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero =>
      intro c s _
      simp [lamS_zero]
    | succ t =>
      intro c s hs
      obtain ⟨C, hC, hs0C, hdimC⟩ := stabilizerState_mem_dim1_code (s 0) (hs 0)
      have hcount : 1 ≤ countIn s C := by
        unfold countIn
        exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0C⟩⟩
      have hb0 : (0 : ℝ) ≤ (2 : ℝ) ^ t - 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        linarith
      have hrec : ∀ m : ℕ, m ≤ (t + 1) - 1 → ∀ (c' : Fin m → ℂ) (s' : Fin m → QState n),
          (∀ j, IsStabilizerState (s' j)) →
          lamS (∑ j, c' j • s' j) ^ 2 ≤ ((2 : ℝ) ^ t - 1) * normSq (∑ j, c' j • s' j) := by
        intro m hm c' s' hs'
        have h1 := ih m (by omega) c' s' hs'
        have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : ((2 : ℝ) ^ m - 1) * normSq (∑ j, c' j • s' j) ≤
            ((2 : ℝ) ^ t - 1) * normSq (∑ j, c' j • s' j) :=
          mul_le_mul_of_nonneg_right (by linarith) (normSq_nonneg _)
        exact le_trans h1 h2
      have h34 := lemma_3_4 1 ((2 : ℝ) ^ t - 1) hb0 1 (t + 1) c s hs (∑ i, c i • s i) rfl
        C hC (by simp [hdimC]) hcount hrec
      have heq : (1 : ℝ) + 2 * ((2 : ℝ) ^ t - 1) = (2 : ℝ) ^ (t + 1) - 1 := by
        rw [pow_succ]; ring
      rwa [heq] at h34

/-- Theorem 3.5 (Finite stabilizer rank–extent bound; arXiv:2610.06819v1, p. 13). If
`χ(v) ≤ k`, then for `k ≥ 2` and every `2 ≤ r ≤ k`,
`ξ(v) ≤ (2k)^{4r} (2^{⌊k/r⌋+1} - 1) ‖v‖²` (eq. (3.4)); and for all `k ≥ 1`,
`ξ(v) ≤ (2^k - 1) ‖v‖²`. -/
theorem theorem_3_5 (n k : ℕ) (v : QState n) (hv : stabRank v ≤ k) :
    (2 ≤ k → ∀ r : ℕ, 2 ≤ r → r ≤ k →
      extent v ≤ (2 * (k : ℝ)) ^ (4 * r) * ((2 : ℝ) ^ (k / r + 1) - 1) * normSq v) ∧
    (1 ≤ k → extent v ≤ ((2 : ℝ) ^ k - 1) * normSq v) := by
  classical
  obtain ⟨t0, ht0_le, c0, s0, hs0, hv0⟩ := exists_stab_decomp_of_stabRank_le v hv
  constructor
  · intro hk r hr hrk
    set D : ℝ := (2 * (k : ℝ)) ^ (4 * r)
    have hD0 : 0 ≤ D := by positivity
    have hstrong : ∀ t : ℕ, t ≤ k → ∀ (c : Fin t → ℂ) (s : Fin t → QState n),
        (∀ i, IsStabilizerState (s i)) →
        lamS (∑ i, c i • s i) ^ 2 ≤ D * ((2 : ℝ) ^ (t / r + 1) - 1) * normSq (∑ i, c i • s i) := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht c s hs
        rcases lemma_3_3 k r hk hr hrk t ht c s hs (∑ i, c i • s i) rfl with hcluster | hbound
        · rcases hcluster with ⟨C, hC, hdimC, hcount⟩
          have hrt : r ≤ t := by
            have hct : countIn s C ≤ t := by
              unfold countIn
              calc (Finset.univ.filter fun i : Fin t => s i ∈ C).card
                  ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ _
                _ = t := Fintype.card_fin t
            omega
          have hdiv : (t - r) / r + 1 = t / r := by
            have htr : t = (t - r) + r := by omega
            conv_rhs => rw [htr]
            rw [Nat.add_div_right (t - r) (by omega)]
          let b : ℝ := D * ((2 : ℝ) ^ (t / r) - 1)
          have hb0 : 0 ≤ b := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (t / r) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
            exact mul_nonneg hD0 (by linarith)
          have hrec : ∀ m : ℕ, m ≤ t - r → ∀ (c' : Fin m → ℂ) (s' : Fin m → QState n),
              (∀ j, IsStabilizerState (s' j)) →
              lamS (∑ j, c' j • s' j) ^ 2 ≤ b * normSq (∑ j, c' j • s' j) := by
            intro m hm c' s' hs'
            have hmlt : m < t := by omega
            have hmk : m ≤ k := by omega
            have h1 := ih m hmlt hmk c' s' hs'
            have hmdiv : m / r + 1 ≤ t / r := by
              have := Nat.div_le_div_right (c := r) hm
              omega
            have hpow : (2 : ℝ) ^ (m / r + 1) ≤ (2 : ℝ) ^ (t / r) :=
              pow_le_pow_right₀ (by norm_num) hmdiv
            have h2 : D * ((2 : ℝ) ^ (m / r + 1) - 1) ≤ b :=
              mul_le_mul_of_nonneg_left (by linarith) hD0
            exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (normSq_nonneg _))
          have h34 := lemma_3_4 D b hb0 r t c s hs (∑ i, c i • s i) rfl C hC hdimC hcount hrec
          have heq : D + 2 * b = D * ((2 : ℝ) ^ (t / r + 1) - 1) := by
            dsimp only [b]; rw [pow_succ]; ring
          rwa [heq] at h34
        · have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (t / r + 1) - 1 := by
            have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (t / r + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.succ_pos (t / r))
            linarith
          have hDle : D ≤ D * ((2 : ℝ) ^ (t / r + 1) - 1) := by nlinarith
          exact le_trans hbound (mul_le_mul_of_nonneg_right hDle (normSq_nonneg _))
    unfold extent
    rw [hv0]
    have h1 := hstrong t0 ht0_le c0 s0 hs0
    have hdiv_le : t0 / r + 1 ≤ k / r + 1 := Nat.add_le_add_right (Nat.div_le_div_right ht0_le) 1
    have hpow_le : (2 : ℝ) ^ (t0 / r + 1) ≤ (2 : ℝ) ^ (k / r + 1) :=
      pow_le_pow_right₀ (by norm_num) hdiv_le
    have hcoeff : D * ((2 : ℝ) ^ (t0 / r + 1) - 1) ≤ D * ((2 : ℝ) ^ (k / r + 1) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hD0
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff (normSq_nonneg _))
  · intro _
    unfold extent
    rw [hv0]
    have h1 := lamS_sq_le_two_pow_sub_one t0 c0 s0 hs0
    have hpow : (2 : ℝ) ^ t0 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) ht0_le
    exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) (normSq_nonneg _))

private lemma eight_mul_add_eight_le_two_pow (m : ℕ) (hm : 6 ≤ m) : 8 * m + 8 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h8 : 8 ≤ 2 ^ m := by omega
    rw [pow_succ]; omega

/-- Corollary 3.6 (Uniform stabilizer rank–extent bound; arXiv:2610.06819v1, p. 14). With
`S(0) = 0` and `S(k) = 2^{12 √(k log₂(2k))}` for `k ≥ 1`, `χ(v) ≤ k` implies
`ξ(v) ≤ S(k) ‖v‖²`. -/
theorem corollary_3_6 (n k : ℕ) (v : QState n) (hv : stabRank v ≤ k) :
    extent v ≤ boundS k * normSq v := by
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨t, ht, c, s, _, hv0⟩ := exists_stab_decomp_of_stabRank_le v hv
    have ht0 : t = 0 := by omega
    subst ht0
    have hvz : v = 0 := by simp [hv0]
    simp [hvz, extent, lamS_zero, boundS]
  · have hk1 : 1 ≤ k := by omega
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    set L : ℝ := Real.logb 2 (2 * (k : ℝ))
    have hL_ge1 : (1 : ℝ) ≤ L := by
      have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
      rwa [Real.logb_self_eq_one (by norm_num)] at h1
    have hL_pos : 0 < L := by linarith
    have hboundS : boundS k = (2 : ℝ) ^ (12 * Real.sqrt ((k : ℝ) * L)) := by
      simp [boundS, hk0, L]
    rw [hboundS]
    by_cases hsmall : k ≤ 144
    · have h35 := (theorem_3_5 n k v hv).2 hk1
      have hle_exp : (k : ℝ) ≤ 12 * Real.sqrt ((k : ℝ) * L) := by
        have hk_le : (k : ℝ) ≤ 144 := by exact_mod_cast hsmall
        have hsq : (k : ℝ) ^ 2 ≤ (12 * Real.sqrt ((k : ℝ) * L)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [Real.sqrt_nonneg ((k : ℝ) * L)]
      have hpow : (2 : ℝ) ^ k - 1 ≤ (2 : ℝ) ^ (12 * Real.sqrt ((k : ℝ) * L)) := by
        calc (2 : ℝ) ^ k - 1 ≤ (2 : ℝ) ^ k := by linarith
          _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
          _ ≤ (2 : ℝ) ^ (12 * Real.sqrt ((k : ℝ) * L)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
      exact le_trans h35 (mul_le_mul_of_nonneg_right hpow (normSq_nonneg _))
    · have hk_big : 145 ≤ k := by omega
      have hk2 : 2 ≤ k := by omega
      have hL_le : L ≤ (k : ℝ) / 4 := by
        let m := k / 4
        have hm6 : 6 ≤ m := by omega
        have h2k_le : 2 * k ≤ 2 ^ m := by
          have h1 := eight_mul_add_eight_le_two_pow m hm6
          omega
        have h2k_leR : 2 * (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2k_le
        have hlog1 : Real.logb 2 (2 * (k : ℝ)) ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2k_leR
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog1
        have hmR : (m : ℝ) ≤ (k : ℝ) / 4 := by
          have h1 : 4 * m ≤ k := by omega
          have h1R : 4 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
          linarith
        exact le_trans hlog1 hmR
      set u : ℝ := Real.sqrt ((k : ℝ) / L)
      have hu_ge2 : (2 : ℝ) ≤ u := by
        have h4 : (4 : ℝ) ≤ (k : ℝ) / L := by
          rw [le_div_iff₀ hL_pos]; linarith
        have hsqrt4 : Real.sqrt 4 ≤ u := Real.sqrt_le_sqrt h4
        have : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have hu_pos : 0 < u := by linarith
      set r : ℕ := Nat.ceil u
      have hr_ge2 : 2 ≤ r := by
        have : (2 : ℝ) ≤ (r : ℝ) := le_trans hu_ge2 (Nat.le_ceil u)
        exact_mod_cast this
      have hr_le_k : r ≤ k := by
        refine Nat.ceil_le.mpr ?_
        have h1 : (k : ℝ) / L ≤ (k : ℝ) := div_le_self (by positivity) hL_ge1
        have h2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have h3 : (k : ℝ) / L ≤ (k : ℝ) ^ 2 := le_trans h1 h2
        calc u = Real.sqrt ((k : ℝ) / L) := rfl
          _ ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt h3
          _ = (k : ℝ) := Real.sqrt_sq (by positivity)
      have hr_ge_u : u ≤ (r : ℝ) := Nat.le_ceil u
      have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
      have hr_le_15u : (r : ℝ) ≤ (3 / 2 : ℝ) * u := by
        have hlt : (r : ℝ) < u + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have h35 := (theorem_3_5 n k v hv).1 hk2 r hr_ge2 hr_le_k
      -- Rewrite `(2 * k) ^ (4 * r) * (2 ^ (k / r + 1) - 1) ≤ 2 ^ (4 * r * L + k / r + 1)`
      have h2k_eq : 2 * (k : ℝ) = (2 : ℝ) ^ L :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      have hprod_le : (2 * (k : ℝ)) ^ (4 * r) * ((2 : ℝ) ^ (k / r + 1) - 1) ≤
          (2 : ℝ) ^ (4 * (r : ℝ) * L + ((k / r : ℕ) : ℝ) + 1) := by
        have h1 : (2 * (k : ℝ)) ^ (4 * r) * ((2 : ℝ) ^ (k / r + 1) - 1) ≤
            (2 * (k : ℝ)) ^ (4 * r) * (2 : ℝ) ^ (k / r + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (2 * (k : ℝ)) ^ (4 * r) = (2 : ℝ) ^ (4 * (r : ℝ) * L) := by
          rw [h2k_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        have h3 : (2 : ℝ) ^ (k / r + 1) = (2 : ℝ) ^ (((k / r : ℕ) : ℝ) + 1) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
        have h4 : (2 * (k : ℝ)) ^ (4 * r) * (2 : ℝ) ^ (k / r + 1) =
            (2 : ℝ) ^ (4 * (r : ℝ) * L + ((k / r : ℕ) : ℝ) + 1) := by
          rw [h2, h3, ← Real.rpow_add (by norm_num)]
          congr 1; ring
        exact le_trans h1 (le_of_eq h4)
      -- Bound the exponent by `8 * sqrt(k * L) ≤ 12 * sqrt(k * L)`!
      set S : ℝ := Real.sqrt ((k : ℝ) * L)
      have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
      have huL : u * L = S := by
        have hsq : (u * L) ^ 2 = S ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp
        nlinarith [mul_nonneg (le_of_lt hu_pos) (le_of_lt hL_pos)]
      have hku : (k : ℝ) / u = S := by
        rw [div_eq_iff hu_pos.ne']
        have hsq : (S * u) ^ 2 = (k : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp
        nlinarith [mul_nonneg (le_of_lt hS_pos) (le_of_lt hu_pos)]
      have hkr_le : ((k / r : ℕ) : ℝ) ≤ S := by
        have hmul_nat : (k / r) * r ≤ k := Nat.div_mul_le_self k r
        have hmulR : ((k / r : ℕ) : ℝ) * (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmul_nat
        have hdiv1 : ((k / r : ℕ) : ℝ) ≤ (k : ℝ) / (r : ℝ) := (le_div_iff₀ hr_pos).mpr hmulR
        have hdiv2 : (k : ℝ) / (r : ℝ) ≤ (k : ℝ) / u :=
          div_le_div_of_nonneg_left (by positivity) hu_pos hr_ge_u
        linarith
      have hS_ge1 : (1 : ℝ) ≤ S := by
        have h1 : (1 : ℝ) ≤ (k : ℝ) * L := by nlinarith
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ S := Real.sqrt_le_sqrt h1
      have hexp_le : 4 * (r : ℝ) * L + ((k / r : ℕ) : ℝ) + 1 ≤ 12 * S := by
        have hterm1 : 4 * (r : ℝ) * L ≤ 6 * S := by
          have := mul_le_mul_of_nonneg_right hr_le_15u (le_of_lt hL_pos)
          nlinarith
        linarith
      have hcoeff_le : (2 * (k : ℝ)) ^ (4 * r) * ((2 : ℝ) ^ (k / r + 1) - 1) ≤ (2 : ℝ) ^ (12 * S) :=
        le_trans hprod_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
      exact le_trans h35 (mul_le_mul_of_nonneg_right hcoeff_le (normSq_nonneg _))

/-- Theorem 1.1 (Stabilizer rank–extent bound; arXiv:2610.06819v1, p. 3). There is a universal
constant `c > 0` such that for every `n ≥ 1`, every `k ≥ 1` and every vector `v` on `n` qubits with
`χ(v) ≤ k`, `ξ(v) ≤ 2^{c √(k log₂(k+1))} ‖v‖²` (eq. (1.1)). -/
theorem theorem_1_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → ∀ v : QState n, stabRank v ≤ k →
      extent v ≤ (2 : ℝ) ^ (c * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))) * normSq v := by
  refine ⟨24, by norm_num, fun n _ k hk v hv => ?_⟩
  have hcor := corollary_3_6 n k v hv
  have hk0 : k ≠ 0 := by omega
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  simp only [boundS, hk0, ↓reduceIte] at hcor
  have h2k_le : 2 * (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hlog_le : Real.logb 2 (2 * (k : ℝ)) ≤ 2 * Real.logb 2 ((k : ℝ) + 1) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2k_le
    rwa [Real.logb_pow, Nat.cast_ofNat] at h1
  have hlog_nn : 0 ≤ Real.logb 2 ((k : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hexp_le : 12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) ≤
      24 * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1)) := by
    have hsq : (12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ)))) ^ 2 ≤
        (24 * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))) ^ 2 := by
      have h2k_log_nn : 0 ≤ Real.logb 2 (2 * (k : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))),
               Real.sqrt_nonneg ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))]
  have hrpow : (2 : ℝ) ^ (12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ)))) ≤
      (2 : ℝ) ^ (24 * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  exact le_trans hcor (mul_le_mul_of_nonneg_right hrpow (normSq_nonneg _))




-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Complete proofs of Section 6 theorems of Sinha & Lovitz (arXiv:2610.06819v1):
--   * `StabExtentRank.theorem_6_1` (552a6446) — Uniform span and robust fidelity bounds
--   * `StabExtentRank.corollary_6_2` (3726fc28) — Fidelity forces nearly quadratic rank
--   * `StabExtentRank.corollary_6_5` (cc326267) — Exponentially small target overlap
--   * `StabExtentRank.corollary_6_6` (96229b9d) — The quantitative rank–fidelity conjecture



/-! ## Helper: fidelity–extent duality and inner-product identities -/

private lemma inner_sum_right_s6 {n : ℕ} {ι : Type*} (S : Finset ι) (ϕ : QState n) (f : ι → QState n) :
    inner ϕ (∑ i ∈ S, f i) = ∑ i ∈ S, inner ϕ (f i) := by
  unfold inner
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma inner_smul_right_s6 {n : ℕ} (ϕ v : QState n) (c : ℂ) :
    inner ϕ (c • v) = c * inner ϕ v := by
  unfold inner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma inner_self_eq_normSq_s6 {n : ℕ} (v : QState n) :
    inner v v = (normSq v : ℂ) := by
  unfold inner normSq
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

private lemma norm_inner_le_sqrt_normSq {n : ℕ} (v w : QState n) :
    ‖inner v w‖ ^ 2 ≤ normSq v * normSq w := by
  have h1 : ‖inner v w‖ ≤ ∑ x : Bits n, ‖v x‖ * ‖w x‖ := by
    unfold inner
    calc ‖∑ x, conj (v x) * w x‖ ≤ ∑ x, ‖conj (v x) * w x‖ := norm_sum_le _ _
      _ = ∑ x, ‖v x‖ * ‖w x‖ := Finset.sum_congr rfl fun x _ => by rw [norm_mul, Complex.norm_conj]
  have hcs : (∑ x : Bits n, ‖v x‖ * ‖w x‖) ^ 2 ≤ (∑ x : Bits n, ‖v x‖ ^ 2) * (∑ x : Bits n, ‖w x‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖v x‖) (fun x => ‖w x‖)
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) hcs

private lemma normSq_stabState_eq_one {n : ℕ} {s : QState n} (hs : IsStabilizerState s) :
    normSq s = 1 := by
  obtain ⟨U, hU, rfl⟩ := hs
  have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  have h1 : inner (U *ᵥ zeroState n) (U *ᵥ zeroState n) = inner (zeroState n) (zeroState n) := by
    unfold inner
    calc ∑ x, conj ((U *ᵥ zeroState n) x) * (U *ᵥ zeroState n) x
        = ∑ x, (∑ y, conj (U x y) * conj (zeroState n y)) * (∑ z, U x z * zeroState n z) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      _ = ∑ y, ∑ z, conj (zeroState n y) * zeroState n z * (∑ x, Uᴴ y x * U x z) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Matrix.conjTranspose_apply, Complex.star_def]; ring
      _ = ∑ y, conj (zeroState n y) * zeroState n y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have hmul : ∀ z, ∑ x, Uᴴ y x * U x z = (1 : Op n) y z := fun z => by
            rw [← hU1]; rfl
          simp_rw [hmul, Matrix.one_apply]
          rw [Finset.sum_eq_single y]
          · simp
          · intro z _ hzy; simp [Ne.symm hzy]
          · intro h; exact (h (Finset.mem_univ _)).elim
  have hz : normSq (zeroState n) = 1 := by
    unfold normSq zeroState
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hc : (normSq (U *ᵥ zeroState n) : ℂ) = 1 := by
    rw [← inner_self_eq_normSq_s6, h1, inner_self_eq_normSq_s6, hz]; norm_num
  exact_mod_cast hc

private lemma stabFid_bddAbove {n : ℕ} (ϕ : QState n) :
    BddAbove {r : ℝ | ∃ s : QState n, IsStabilizerState s ∧ r = ‖inner s ϕ‖ ^ 2} := by
  refine ⟨normSq ϕ, ?_⟩
  rintro r ⟨s, hs, rfl⟩
  have h1 := norm_inner_le_sqrt_normSq s ϕ
  rw [normSq_stabState_eq_one hs, one_mul] at h1
  exact h1

private lemma stabFid_nonneg {n : ℕ} (ϕ : QState n) : 0 ≤ stabFid ϕ := by
  unfold stabFid
  let v1 : QState n := fun _ => 1
  obtain ⟨_, m, c, s, hs, hv1, _⟩ := lamS_set_nonempty v1
  have hm : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    subst h0
    have := congrFun hv1 (fun _ => false)
    simp [v1] at this
  exact le_trans (sq_nonneg _) (le_csSup (stabFid_bddAbove ϕ) ⟨s ⟨0, hm⟩, hs ⟨0, hm⟩, rfl⟩)

private lemma stabFid_pos_of_normSq_one {n : ℕ} {ϕ : QState n} (hϕ : normSq ϕ = 1) :
    0 < stabFid ϕ := by
  obtain ⟨_, m, c, s, hs, hv, _⟩ := lamS_set_nonempty ϕ
  have hex : ∃ j : Fin m, inner (s j) ϕ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hinn0 : inner ϕ ϕ = 0 := by
      have hsym : ∀ j, inner ϕ (s j) = 0 := fun j => by
        have : inner ϕ (s j) = conj (inner (s j) ϕ) := by
          unfold inner; rw [map_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [map_mul, Complex.conj_conj, mul_comm]
        rw [this, hall j, map_zero]
      calc inner ϕ ϕ = inner ϕ (∑ j, c j • s j) := congrArg (inner ϕ) hv
        _ = ∑ j, c j * inner ϕ (s j) := by
            rw [inner_sum_right_s6]; exact Finset.sum_congr rfl fun j _ => inner_smul_right_s6 _ _ _
        _ = 0 := by simp [hsym]
    rw [inner_self_eq_normSq_s6, hϕ] at hinn0
    norm_num at hinn0
  obtain ⟨j, hj⟩ := hex
  have hpos : 0 < ‖inner (s j) ϕ‖ ^ 2 := by positivity
  exact lt_of_lt_of_le hpos (le_csSup (stabFid_bddAbove ϕ) ⟨s j, hs j, rfl⟩)

private lemma norm_inner_sq_le_extent_mul_stabFid {n : ℕ} (ϕ v : QState n) :
    ‖inner ϕ v‖ ^ 2 ≤ extent v * stabFid ϕ := by
  have hfid_ge : ∀ s : QState n, IsStabilizerState s → ‖inner ϕ s‖ ≤ Real.sqrt (stabFid ϕ) := by
    intro s hs
    have hconj : ‖inner ϕ s‖ = ‖inner s ϕ‖ := by
      have hsym : inner ϕ s = conj (inner s ϕ) := by
        unfold inner; rw [map_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [map_mul, Complex.conj_conj, mul_comm]
      rw [hsym, Complex.norm_conj]
    rw [hconj]
    exact Real.le_sqrt_of_sq_le (le_csSup (stabFid_bddAbove ϕ) ⟨s, hs, rfl⟩)
  have hdecomp : ∀ r ∈ {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState n),
      (∀ j, IsStabilizerState (s j)) ∧ v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖},
      ‖inner ϕ v‖ ≤ Real.sqrt (stabFid ϕ) * r := by
    rintro r ⟨m, c, s, hs, rfl, rfl⟩
    rw [inner_sum_right_s6]
    calc ‖∑ j, inner ϕ (c j • s j)‖
        ≤ ∑ j, ‖inner ϕ (c j • s j)‖ := norm_sum_le _ _
      _ = ∑ j, ‖c j‖ * ‖inner ϕ (s j)‖ := Finset.sum_congr rfl fun j _ => by
            rw [inner_smul_right_s6, norm_mul]
      _ ≤ ∑ j, ‖c j‖ * Real.sqrt (stabFid ϕ) := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hfid_ge (s j) (hs j)) (norm_nonneg _)
      _ = Real.sqrt (stabFid ϕ) * ∑ j, ‖c j‖ := by rw [← Finset.sum_mul, mul_comm]
  have hlin : ‖inner ϕ v‖ ≤ Real.sqrt (stabFid ϕ) * lamS v := by
    by_cases hfid0 : Real.sqrt (stabFid ϕ) = 0
    · obtain ⟨r₀, hr₀⟩ := lamS_set_nonempty v
      have h0 := hdecomp r₀ hr₀
      rw [hfid0, zero_mul] at h0 ⊢; exact h0
    · have hfid_pos : 0 < Real.sqrt (stabFid ϕ) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hfid0)
      have hle : ‖inner ϕ v‖ / Real.sqrt (stabFid ϕ) ≤ lamS v := by
        unfold lamS
        refine le_csInf (lamS_set_nonempty v) fun r hr => ?_
        rw [div_le_iff₀ hfid_pos]
        have := hdecomp r hr; linarith
      rw [div_le_iff₀ hfid_pos] at hle; linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
  rw [mul_pow, Real.sq_sqrt (stabFid_nonneg ϕ), mul_comm] at hsq
  exact hsq

private lemma stabRank_le_of_decomp {n m : ℕ} (v : QState n) (c : Fin m → ℂ) (s : Fin m → QState n)
    (hs : ∀ j, IsStabilizerState (s j)) (hv : v = ∑ j, c j • s j) :
    stabRank v ≤ m := by
  unfold stabRank
  refine Nat.sInf_le ⟨c, s, hs, fun x => ?_⟩
  rw [hv]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma stabRank_pos_of_normSq_pos {n : ℕ} {v : QState n} (hv : 0 < normSq v) :
    1 ≤ stabRank v := by
  by_contra h0
  have hr0 : stabRank v = 0 := by omega
  have hne : {r : ℕ | ∃ (c : Fin r → ℂ) (φ : Fin r → QState n),
      (∀ j, IsStabilizerState (φ j)) ∧ ∀ x, v x = ∑ j, c j * φ j x}.Nonempty := by
    obtain ⟨_, m, c, s, hs, hveq, _⟩ := lamS_set_nonempty v
    exact ⟨m, c, s, hs, fun x => by rw [hveq]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]⟩
  obtain ⟨c, φ, _, hvx⟩ := Nat.sInf_mem hne
  have hv0 : v = 0 := by
    ext x
    rw [hvx x]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hlt : j.val < stabRank v := j.isLt
    omega
  have : normSq v = 0 := by rw [hv0]; unfold normSq; simp
  linarith

/-! ## Theorem 6.1 (Uniform span and robust fidelity bounds; arXiv:2610.06819v1, p. 19) -/

theorem theorem_6_1 (n k : ℕ) :
    (∀ (m : ℕ), m ≤ k → ∀ (s : Fin m → QState n), (∀ j, IsStabilizerState (s j)) →
      ∀ P : Op n, IsOrthProj P (Submodule.span ℂ (Set.range s)) →
      ∀ ϕ : QState n, normSq (P *ᵥ ϕ) ≤ boundS k * stabFid ϕ) ∧
    (∀ ϕ : QState n, normSq ϕ = 1 → ∀ δ : ℝ, 0 ≤ δ → δ < 1 → approxRank δ ϕ ≤ k →
      (1 - δ ^ 2) / boundS k ≤ stabFid ϕ) := by
  constructor
  · intro m hm s hs P hP ϕ
    obtain ⟨hPP, hPH, hfix⟩ := hP
    let v : QState n := P *ᵥ ϕ
    have hv_mem : v ∈ Submodule.span ℂ (Set.range s) :=
      (hfix v).mpr (by dsimp only [v]; rw [Matrix.mulVec_mulVec, hPP])
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
    obtain ⟨c, hc⟩ := hv_mem
    have hrank : stabRank v ≤ k := le_trans (stabRank_le_of_decomp v c s hs hc.symm) hm
    have hext : extent v ≤ boundS k * normSq v := corollary_3_6 n k v hrank
    have hdual : ‖inner ϕ v‖ ^ 2 ≤ extent v * stabFid ϕ := norm_inner_sq_le_extent_mul_stabFid ϕ v
    -- Show `inner ϕ (P *ᵥ ϕ) = (normSq (P *ᵥ ϕ) : ℂ)`!
    have hinn : inner ϕ v = (normSq v : ℂ) := by
      rw [← inner_self_eq_normSq_s6]
      dsimp only [v]
      have hv_eq : P *ᵥ ϕ = (P * P) *ᵥ ϕ := by rw [hPP]
      calc inner ϕ (P *ᵥ ϕ)
          = ∑ x, conj (ϕ x) * ((P * P) *ᵥ ϕ) x := by rw [← hv_eq]; rfl
        _ = ∑ x, conj (ϕ x) * (∑ y, P x y * (P *ᵥ ϕ) y) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Matrix.mulVec_mulVec]; rfl
        _ = ∑ y, (∑ x, conj (ϕ x) * P x y) * (P *ᵥ ϕ) y := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ y, conj ((P *ᵥ ϕ) y) * (P *ᵥ ϕ) y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            have hconj : conj ((P *ᵥ ϕ) y) = ∑ x, conj (P y x) * conj (ϕ x) := by
              simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
            rw [hconj]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hPy : conj (P y x) = P x y := by
              have := congrFun (congrFun hPH x) y
              simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
            rw [hPy, mul_comm]
    have hnorm_in : ‖inner ϕ v‖ ^ 2 = normSq v ^ 2 := by
      rw [hinn, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg v)]
    rw [hnorm_in] at hdual
    by_cases hv0 : normSq v = 0
    · rw [hv0]
      have hbk : 0 ≤ boundS k := by
        unfold boundS; split_ifs; exact le_rfl; positivity
      exact mul_nonneg hbk (stabFid_nonneg ϕ)
    · have hv_pos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv0)
      have hmul : normSq v * normSq v ≤ (boundS k * stabFid ϕ) * normSq v := by
        calc normSq v * normSq v = normSq v ^ 2 := (sq _).symm
          _ ≤ extent v * stabFid ϕ := hdual
          _ ≤ (boundS k * normSq v) * stabFid ϕ := mul_le_mul_of_nonneg_right hext (stabFid_nonneg ϕ)
          _ = (boundS k * stabFid ϕ) * normSq v := by ring
      exact le_of_mul_le_mul_right hmul hv_pos
  · intro ϕ hϕ δ hδ0 hδ1 happrox
    have hne : {r : ℕ | ∃ v : QState n, vnorm (v - ϕ) ≤ δ ∧ stabRank v = r}.Nonempty :=
      ⟨stabRank ϕ, ϕ, by simp [vnorm, normSq, hδ0], rfl⟩
    obtain ⟨v, hv_dist, hv_rank⟩ := Nat.sInf_mem hne
    have hrank_le : stabRank v ≤ k := by rw [hv_rank]; exact happrox
    have hdist_sq : normSq (v - ϕ) ≤ δ ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv_dist 2
      unfold vnorm at hsq
      rwa [Real.sq_sqrt (normSq_nonneg _)] at hsq
    -- Expand `normSq (v - ϕ) = normSq v + normSq ϕ - 2 * Re(inner ϕ v)`
    have hexpand : normSq (v - ϕ) = normSq v + normSq ϕ - 2 * (inner ϕ v).re := by
      unfold normSq inner
      rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : ‖v x - ϕ x‖ ^ 2 = ‖v x‖ ^ 2 + ‖ϕ x‖ ^ 2 - 2 * (conj (ϕ x) * v x).re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      exact h1
    have hre_ge : normSq v + (1 - δ ^ 2) ≤ 2 * (inner ϕ v).re := by linarith
    have hre_le_norm : (inner ϕ v).re ≤ ‖inner ϕ v‖ := Complex.re_le_norm _
    have h1d2_pos : 0 < 1 - δ ^ 2 := by nlinarith
    have hnorm_v_pos : 0 < normSq v := by
      by_contra hnv
      have hnv0 : normSq v = 0 := le_antisymm (not_lt.mp hnv) (normSq_nonneg v)
      have hv0 : v = 0 := by
        ext x
        have hle : ‖v x‖ ^ 2 ≤ normSq v :=
          Finset.single_le_sum (fun y _ => sq_nonneg ‖v y‖) (Finset.mem_univ x)
        have : ‖v x‖ = 0 := by nlinarith
        exact norm_eq_zero.mp this
      have h0 : normSq (v - ϕ) = 1 := by
        rw [hv0, zero_sub]
        have : normSq (-ϕ) = normSq ϕ := by unfold normSq; simp
        rw [this, hϕ]
      nlinarith
    -- AM-GM: `(normSq v + (1 - δ²))² ≥ 4 * (1 - δ²) * normSq v` -> `‖inner ϕ v‖² ≥ (1 - δ²) * normSq v`!
    have hinn_lb : (1 - δ ^ 2) * normSq v ≤ ‖inner ϕ v‖ ^ 2 := by
      have hsq1 : (normSq v + (1 - δ ^ 2)) ^ 2 ≤ (2 * ‖inner ϕ v‖) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg (normSq v - (1 - δ ^ 2))]
    have hdual : ‖inner ϕ v‖ ^ 2 ≤ extent v * stabFid ϕ := norm_inner_sq_le_extent_mul_stabFid ϕ v
    have hext : extent v ≤ boundS k * normSq v := corollary_3_6 n k v hrank_le
    have h1 : (1 - δ ^ 2) * normSq v ≤ (boundS k * stabFid ϕ) * normSq v := by
      calc (1 - δ ^ 2) * normSq v ≤ ‖inner ϕ v‖ ^ 2 := hinn_lb
        _ ≤ extent v * stabFid ϕ := hdual
        _ ≤ (boundS k * normSq v) * stabFid ϕ := mul_le_mul_of_nonneg_right hext (stabFid_nonneg ϕ)
        _ = (boundS k * stabFid ϕ) * normSq v := by ring
    have h2 : 1 - δ ^ 2 ≤ boundS k * stabFid ϕ := le_of_mul_le_mul_right h1 hnorm_v_pos
    have hk1 : 1 ≤ k := le_trans (stabRank_pos_of_normSq_pos hnorm_v_pos) hrank_le
    have hbk_pos : 0 < boundS k := by
      have hk0 : k ≠ 0 := by omega
      simp only [boundS, hk0, ↓reduceIte]; positivity
    exact (div_le_iff₀ hbk_pos).mpr (by linarith)

/-! ## Helper: 8-line algebraic inversion of `2^{12 √(k log₂(2k))}` -/

private lemma inv_boundS_le {k : ℕ} {a : ℝ} (ha : 1 ≤ a) (hk1 : 1 ≤ k)
    (hle : a ≤ 12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ)))) :
    (1 / 576 : ℝ) * a ^ 2 / Real.logb 2 (1 + a) ≤ (k : ℝ) := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (1 + a) := by
    have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (1 + a) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hlog_pos : 0 < Real.logb 2 (1 + a) := by linarith
  by_cases hbig : 2 * (k : ℝ) ≤ (1 + a) ^ 4
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hlog2k : Real.logb 2 (2 * (k : ℝ)) ≤ 4 * Real.logb 2 (1 + a) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hbig
      rwa [Real.logb_pow, Nat.cast_ofNat] at h1
    have hsq : a ^ 2 ≤ 144 * ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
      have h1 := pow_le_pow_left₀ (by linarith) hle 2
      have hlog_nn : 0 ≤ Real.logb 2 (2 * (k : ℝ)) := by
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        exact Real.logb_nonneg (by norm_num) (by linarith)
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      linarith
    have h576 : a ^ 2 ≤ 576 * (k : ℝ) * Real.logb 2 (1 + a) := by nlinarith
    rw [div_le_iff₀ hlog_pos]; linarith
  · push_neg at hbig
    have h1 : (1 + a) ^ 4 ≥ 2 * a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
    have h2 : a ^ 2 ≤ (k : ℝ) := by nlinarith
    rw [div_le_iff₀ hlog_pos]; nlinarith

/-! ## Corollary 6.2 (Fidelity forces nearly quadratic rank; arXiv:2610.06819v1, p. 20) -/

theorem corollary_6_2 :
    ∃ c : ℝ, 0 < c ∧
      (∀ (n : ℕ) (ϕ : QState n), normSq ϕ = 1 → ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        ∀ L : ℝ, L = Real.logb 2 ((1 - δ ^ 2) / stabFid ϕ) → 1 ≤ L →
          c * L ^ 2 / Real.logb 2 (1 + L) ≤ (approxRank δ ϕ : ℝ)) ∧
      (∀ (n : ℕ) (v ϕ : QState n), normSq v = 1 → normSq ϕ = 1 → ∀ α : ℝ, 0 < α →
        α ≤ ‖inner ϕ v‖ ^ 2 →
        ∀ L : ℝ, L = Real.logb 2 (α / stabFid ϕ) → 1 ≤ L →
          c * L ^ 2 / Real.logb 2 (1 + L) ≤ (stabRank v : ℝ)) := by
  refine ⟨1 / 576, by norm_num, ?_, ?_⟩
  · intro n ϕ hϕ δ hδ0 hδ1 L hL hL1
    set k := approxRank δ ϕ
    have h61 := (theorem_6_1 n k).2 ϕ hϕ δ hδ0 hδ1 le_rfl
    have hfid_pos : 0 < stabFid ϕ := stabFid_pos_of_normSq_one hϕ
    have h1d2_pos : 0 < 1 - δ ^ 2 := by nlinarith
    -- `k ≥ 1`: since `approxRank δ ϕ = 0` would mean `v = 0` has `vnorm (-ϕ) ≤ δ < 1`, impossible!
    have hk1 : 1 ≤ k := by
      have hne : {r : ℕ | ∃ v : QState n, vnorm (v - ϕ) ≤ δ ∧ stabRank v = r}.Nonempty :=
        ⟨stabRank ϕ, ϕ, by simp [vnorm, normSq, hδ0], rfl⟩
      obtain ⟨v, hv_dist, hv_rank⟩ := Nat.sInf_mem hne
      have hv_pos : 0 < normSq v := by
        by_contra hnv
        have hnv0 : normSq v = 0 := le_antisymm (not_lt.mp hnv) (normSq_nonneg v)
        have hv0 : v = 0 := by
          ext x
          have hle : ‖v x‖ ^ 2 ≤ normSq v :=
            Finset.single_le_sum (fun y _ => sq_nonneg ‖v y‖) (Finset.mem_univ x)
          exact norm_eq_zero.mp (by nlinarith)
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv_dist 2
        unfold vnorm at hsq
        rw [Real.sq_sqrt (normSq_nonneg _), hv0, zero_sub] at hsq
        have : normSq (-ϕ) = normSq ϕ := by unfold normSq; simp
        rw [this, hϕ] at hsq; nlinarith
      have := stabRank_pos_of_normSq_pos hv_pos
      change 1 ≤ sInf {r : ℕ | ∃ v : QState n, vnorm (v - ϕ) ≤ δ ∧ stabRank v = r}
      rw [← hv_rank]; exact this
    have hk0 : k ≠ 0 := by omega
    have hbk_pos : 0 < boundS k := by simp only [boundS, hk0, ↓reduceIte]; positivity
    have hratio_le : (1 - δ ^ 2) / stabFid ϕ ≤ boundS k := by
      rw [div_le_iff₀ hfid_pos]
      have hmul := (div_le_iff₀ hbk_pos).mp h61
      linarith
    have hL_le : L ≤ 12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
      rw [hL]
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio_le
      simp only [boundS, hk0, ↓reduceIte] at h1
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    exact inv_boundS_le hL1 hk1 hL_le
  · intro n v ϕ hv hϕ α hα hinner L hL hL1
    set k := stabRank v
    have hk1 : 1 ≤ k := stabRank_pos_of_normSq_pos (by linarith)
    have hk0 : k ≠ 0 := by omega
    have hfid_pos : 0 < stabFid ϕ := stabFid_pos_of_normSq_one hϕ
    have hdual : ‖inner ϕ v‖ ^ 2 ≤ extent v * stabFid ϕ := norm_inner_sq_le_extent_mul_stabFid ϕ v
    have hext : extent v ≤ boundS k * normSq v := corollary_3_6 n k v le_rfl
    rw [hv, mul_one] at hext
    have hratio_le : α / stabFid ϕ ≤ boundS k := by
      rw [div_le_iff₀ hfid_pos]
      calc α ≤ ‖inner ϕ v‖ ^ 2 := hinner
        _ ≤ extent v * stabFid ϕ := hdual
        _ ≤ boundS k * stabFid ϕ := mul_le_mul_of_nonneg_right hext (stabFid_nonneg ϕ)
    have hL_le : L ≤ 12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
      rw [hL]
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio_le
      simp only [boundS, hk0, ↓reduceIte] at h1
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    exact inv_boundS_le hL1 hk1 hL_le

/-! ## Corollary 6.5 (Exponentially small target overlap; arXiv:2610.06819v1, p. 21) -/

theorem corollary_6_5 :
    ∀ p q : ℝ, 0 < q → q < p → p < 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (m : ℕ → ℕ) (ϕ v : (n : ℕ) → QState (m n)),
        (∀ n, normSq (ϕ n) = 1) → (∀ n, normSq (v n) = 1) →
        (∀ n, stabFid (ϕ n) ≤ q ^ n) → (∀ n, p ^ n ≤ ‖inner (ϕ n) (v n)‖ ^ 2) →
        ∀ n : ℕ, N ≤ n → c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (stabRank (v n) : ℝ) := by
  intro p q hq hqp hp
  set lam : ℝ := Real.logb 2 (p / q)
  have hpq_gt1 : 1 < p / q := (one_lt_div hq).mpr hqp
  have hlam_pos : 0 < lam := Real.logb_pos (by norm_num) hpq_gt1
  -- Pick `N ≥ 2` with `lam * N ≥ 1`, and `M : ℕ` with `M ≥ 1` and `1 + lam ≤ 2 ^ M` (so `1 + lam * n ≤ n ^ (M + 1)` for `n ≥ 2`!)
  let N : ℕ := max 2 (Nat.ceil (1 / lam))
  let M : ℕ := Nat.ceil (1 + lam) + 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  refine ⟨lam ^ 2 / (576 * (M : ℝ)), by positivity, N, ?_⟩
  intro m ϕ v hϕ hvn hfid hinner n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnR2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlam_n_ge1 : 1 ≤ lam * (n : ℝ) := by
    have h1 : 1 / lam ≤ (n : ℝ) := by
      have h2 : Nat.ceil (1 / lam) ≤ n := le_trans (le_max_right _ _) hn
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h2)
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hlam_pos)
    rwa [mul_one_div_cancel hlam_pos.ne'] at this
  set k := stabRank (v n)
  have hk1 : 1 ≤ k := stabRank_pos_of_normSq_pos (by linarith [hvn n])
  have hk0 : k ≠ 0 := by omega
  have hfid_pos : 0 < stabFid (ϕ n) := stabFid_pos_of_normSq_one (hϕ n)
  have hdual := norm_inner_sq_le_extent_mul_stabFid (ϕ n) (v n)
  have hext := corollary_3_6 (m n) k (v n) le_rfl
  rw [hvn n, mul_one] at hext
  have hp_pos : 0 < p := lt_trans hq hqp
  have hratio : (p / q) ^ n ≤ boundS k := by
    rw [div_pow]
    calc p ^ n / q ^ n ≤ p ^ n / stabFid (ϕ n) :=
          div_le_div_of_nonneg_left (pow_nonneg hp_pos.le n) hfid_pos (hfid n)
      _ ≤ ‖inner (ϕ n) (v n)‖ ^ 2 / stabFid (ϕ n) :=
          div_le_div_of_nonneg_right (hinner n) (le_of_lt hfid_pos)
      _ ≤ (extent (v n) * stabFid (ϕ n)) / stabFid (ϕ n) :=
          div_le_div_of_nonneg_right hdual (le_of_lt hfid_pos)
      _ = extent (v n) := mul_div_cancel_right₀ _ hfid_pos.ne'
      _ ≤ boundS k := hext
  have hlam_n_le : lam * (n : ℝ) ≤ 12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio
    rw [Real.logb_pow] at h1
    simp only [boundS, hk0, ↓reduceIte] at h1
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    linarith
  have hinv := inv_boundS_le hlam_n_ge1 hk1 hlam_n_le
  -- Bound `logb 2 (1 + lam * n) ≤ M * logb 2 n` since `1 + lam * n ≤ n ^ M`!
  have h1ln_le : 1 + lam * (n : ℝ) ≤ (n : ℝ) ^ M := by
    have h1 : 1 + lam ≤ (M : ℝ) - 1 := by
      have : 1 + lam ≤ (Nat.ceil (1 + lam) : ℝ) := Nat.le_ceil _
      dsimp only [M]; push_cast; linarith
    have h2 : 1 + lam * (n : ℝ) ≤ (1 + lam) * (n : ℝ) := by nlinarith
    have hM_pow : (M : ℝ) ≤ (n : ℝ) ^ (M - 1) := by
      have hnat : M ≤ 2 ^ (M - 1) := by
        have hM2 : 2 ≤ M := by dsimp only [M]; omega
        have : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ 2 ^ j := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => norm_num
          | succ j _ ih => rw [pow_succ]; omega
        have := this (M - 1) (by omega)
        omega
      calc (M : ℝ) ≤ (2 : ℝ) ^ (M - 1) := by exact_mod_cast hnat
        _ ≤ (n : ℝ) ^ (M - 1) := pow_le_pow_left₀ (by norm_num) hnR2 _
    calc 1 + lam * (n : ℝ) ≤ (1 + lam) * (n : ℝ) := h2
      _ ≤ (M : ℝ) * (n : ℝ) := by nlinarith
      _ ≤ (n : ℝ) ^ (M - 1) * (n : ℝ) := mul_le_mul_of_nonneg_right hM_pow (by linarith)
      _ = (n : ℝ) ^ M := by
          have hMeq : M = (M - 1) + 1 := by dsimp only [M]; omega
          conv_rhs => rw [hMeq, pow_succ]
  have hlog_le : Real.logb 2 (1 + lam * (n : ℝ)) ≤ (M : ℝ) * Real.logb 2 (n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) h1ln_le
    rwa [Real.logb_pow] at h1
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hlog1_pos : 0 < Real.logb 2 (1 + lam * (n : ℝ)) :=
    Real.logb_pos (by norm_num) (by linarith)
  calc (lam ^ 2 / (576 * (M : ℝ))) * (n : ℝ) ^ 2 / Real.logb 2 (n : ℝ)
      = ((1 / 576 : ℝ) * (lam * (n : ℝ)) ^ 2) / ((M : ℝ) * Real.logb 2 (n : ℝ)) := by field_simp
    _ ≤ ((1 / 576 : ℝ) * (lam * (n : ℝ)) ^ 2) / Real.logb 2 (1 + lam * (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hlog1_pos hlog_le
    _ ≤ (k : ℝ) := hinv

/-! ## Corollary 6.6 (The quantitative rank–fidelity conjecture; arXiv:2610.06819v1, p. 21) -/

theorem corollary_6_6 :
    (∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (ψ : QState n), normSq ψ = 1 → stabRank ψ ≤ k →
      (2 : ℝ) ^ (-(k : ℝ)) / C ≤ stabFid ψ) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ), 1 ≤ k → ∀ ψ : QState n, normSq ψ = 1 → stabRank ψ ≤ k →
      (2 : ℝ) ^ (-(c * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1)))) ≤ stabFid ψ) := by
  constructor
  · refine ⟨1, by norm_num, fun n k ψ hψ hrank => ?_⟩
    rw [div_one]
    have hk1 : 1 ≤ k := le_trans (stabRank_pos_of_normSq_pos (by linarith)) hrank
    have hdual := norm_inner_sq_le_extent_mul_stabFid ψ ψ
    rw [inner_self_eq_normSq_s6, hψ] at hdual
    simp only [Complex.ofReal_one, norm_one, one_pow] at hdual
    have h35 := (theorem_3_5 n k ψ hrank).2 hk1
    rw [hψ, mul_one] at h35
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) * stabFid ψ := by
      have h2k : extent ψ ≤ (2 : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_natCast]; linarith
      calc (1 : ℝ) ≤ extent ψ * stabFid ψ := hdual
        _ ≤ (2 : ℝ) ^ (k : ℝ) * stabFid ψ := mul_le_mul_of_nonneg_right h2k (stabFid_nonneg ψ)
    rw [Real.rpow_neg (by norm_num)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k : ℝ) := by positivity
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith
  · refine ⟨24, by norm_num, fun n k hk ψ hψ hrank => ?_⟩
    have hdual := norm_inner_sq_le_extent_mul_stabFid ψ ψ
    rw [inner_self_eq_normSq_s6, hψ] at hdual
    simp only [Complex.ofReal_one, norm_one, one_pow] at hdual
    have hcor := corollary_3_6 n k ψ hrank
    have hk0 : k ≠ 0 := by omega
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [boundS, hk0, ↓reduceIte, hψ, mul_one] at hcor
    have h2k_le : 2 * (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hlog_le : Real.logb 2 (2 * (k : ℝ)) ≤ 2 * Real.logb 2 ((k : ℝ) + 1) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2k_le
      rwa [Real.logb_pow, Nat.cast_ofNat] at h1
    have hlog_nn : 0 ≤ Real.logb 2 ((k : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    have hexp_le : 12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) ≤
        24 * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1)) := by
      have hsq : (12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ)))) ^ 2 ≤
          (24 * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))) ^ 2 := by
        have h2k_log_nn : 0 ≤ Real.logb 2 (2 * (k : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [Real.sqrt_nonneg ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))),
                 Real.sqrt_nonneg ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))]
    have hext_le : extent ψ ≤ (2 : ℝ) ^ (24 * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))) :=
      le_trans hcor (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (24 * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))) * stabFid ψ :=
      le_trans hdual (mul_le_mul_of_nonneg_right hext_le (stabFid_nonneg ψ))
    rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith




-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Lean 4 proof of StabExtentRank.corollary_6_4 (c4140492): Magic-state tensor powers
-- χ_δ(ϕ^{⊗n}) = Ω_{ϕ,δ}(n² / log n) for every normalized non-stabilizer 1-qubit state ϕ
-- and in particular for |T⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2.

set_option linter.style.haveILetI false
set_option linter.unreachableTactic false



/-! ## Section A: Basic helpers for 1-qubit states, tensor powers, and Clifford unitaries -/

@[simp] private lemma b1_ne_ft : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
  intro h; exact Bool.false_ne_true (congrFun h 0)

@[simp] private lemma b1_ne_tf : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) :=
  b1_ne_ft.symm

private lemma normSq_nonneg_c64 {n : ℕ} (v : QState n) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma normSq_zero_iff_c64 {n : ℕ} (v : QState n) : normSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold normSq at h
    funext x
    have hx : ‖v x‖ ^ 2 = 0 := by
      have hle : ‖v x‖ ^ 2 ≤ ∑ y : Bits n, ‖v y‖ ^ 2 :=
        Finset.single_le_sum (fun y _ => sq_nonneg ‖v y‖) (Finset.mem_univ x)
      linarith [sq_nonneg ‖v x‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · rintro rfl; simp [normSq]

private lemma normSq_smul_c64 {n : ℕ} (c : ℂ) (v : QState n) :
    normSq (c • v) = ‖c‖ ^ 2 * normSq v := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma isClifford_mul {n : ℕ} {U V : Op n}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    IsCliffordUnitary (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun P hP => ?_⟩
  have h1 : (U * V) * P * star (U * V) = U * (V * P * star V) * star U := by
    simp [star_mul, Matrix.mul_assoc]
  rw [h1]
  exact hU.2 _ (hV.2 P hP)

private lemma isClifford_star {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U) :
    IsCliffordUnitary (star U) := by
  have hU_mem : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hU_mem' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr (by simpa [star_star] using hU_mem'), fun P hP => ?_⟩
  have hfin : (pauliGroupSet n).Finite := by
    let f : Fin 4 × Bits n × Bits n → Op n := fun ⟨c, a, b⟩ => Complex.I ^ (c : ℕ) • pauliMatrix a b
    have hsub : pauliGroupSet n ⊆ Set.range f := by
      rintro Q ⟨c, a, b, rfl⟩; exact ⟨(c, a, b), rfl⟩
    exact (Set.finite_range f).subset hsub
  haveI : Finite (pauliGroupSet n) := hfin.to_subtype
  let g : pauliGroupSet n → pauliGroupSet n := fun Q => ⟨U * Q.1 * star U, hU.2 Q.1 Q.2⟩
  have hinj : Function.Injective g := by
    intro Q₁ Q₂ heq
    have hval : U * Q₁.1 * star U = U * Q₂.1 * star U := congrArg Subtype.val heq
    apply Subtype.ext
    calc Q₁.1 = (star U * U) * Q₁.1 * (star U * U) := by rw [hU_mem', Matrix.one_mul, Matrix.mul_one]
      _ = star U * (U * Q₁.1 * star U) * U := by simp only [Matrix.mul_assoc]
      _ = star U * (U * Q₂.1 * star U) * U := by rw [hval]
      _ = (star U * U) * Q₂.1 * (star U * U) := by simp only [Matrix.mul_assoc]
      _ = Q₂.1 := by rw [hU_mem', Matrix.one_mul, Matrix.mul_one]
  obtain ⟨Q, hQ⟩ := Finite.surjective_of_injective hinj ⟨P, hP⟩
  have hval : U * Q.1 * star U = P := congrArg Subtype.val hQ
  have hQeq : star U * P * star (star U) = Q.1 := by
    rw [star_star, ← hval]
    calc star U * (U * Q.1 * star U) * U = (star U * U) * Q.1 * (star U * U) := by simp only [Matrix.mul_assoc]
      _ = Q.1 := by rw [hU_mem', Matrix.one_mul, Matrix.mul_one]
  rw [hQeq]; exact Q.2

private lemma isClifford_phase {n : ℕ} (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    IsCliffordUnitary (ζ • (1 : Op n)) := by
  have hζz : (starRingEnd ℂ) ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, Complex.ofReal_one]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, fun P hP => ?_⟩
  · simp [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hζz]
  · simp [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hζz, hP]

private lemma isStabilizerState_smul_phase {n : ℕ} {s : QState n} (hs : IsStabilizerState s)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) : IsStabilizerState (ζ • s) := by
  obtain ⟨U, hU, rfl⟩ := hs
  refine ⟨(ζ • (1 : Op n)) * U, isClifford_mul (isClifford_phase ζ hζ) hU, ?_⟩
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]

private lemma isStabilizerState_clifford_mulVec {n : ℕ} {U : Op n} {s : QState n}
    (hU : IsCliffordUnitary U) (hs : IsStabilizerState s) :
    IsStabilizerState (U *ᵥ s) := by
  obtain ⟨V, hV, rfl⟩ := hs
  exact ⟨U * V, isClifford_mul hU hV, by rw [Matrix.mulVec_mulVec]⟩

private lemma inner_unitary_mulVec {n : ℕ} (U : Op n) (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (v w : QState n) : inner (U *ᵥ v) (U *ᵥ w) = inner v w := by
  have hU_mem' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [inner, Matrix.mulVec, dotProduct]
  calc ∑ x : Bits n, star (∑ y, U x y * v y) * (∑ z, U x z * w z)
      = ∑ x : Bits n, ∑ y : Bits n, ∑ z : Bits n,
          star (v y) * w z * (star (U x y) * U x z) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ y : Bits n, ∑ z : Bits n, star (v y) * w z * (∑ x : Bits n, star (U x y) * U x z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
    _ = ∑ y : Bits n, ∑ z : Bits n, star (v y) * w z * (if y = z then 1 else 0) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        congr 1
        have hEntry := congrFun (congrFun hU_mem' y) z
        simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hEntry
    _ = ∑ y : Bits n, star (v y) * w y := by
        refine Finset.sum_congr rfl fun y _ => by simp

private lemma inner_self_eq_normSq_c64 {n : ℕ} (v : QState n) :
    inner v v = (normSq v : ℂ) := by
  simp only [inner, normSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma normSq_unitary_mulVec_c64 {n : ℕ} (U : Op n) (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (v : QState n) : normSq (U *ᵥ v) = normSq v := by
  have h : (normSq (U *ᵥ v) : ℂ) = (normSq v : ℂ) := by
    rw [← inner_self_eq_normSq_c64, ← inner_self_eq_normSq_c64]
    exact inner_unitary_mulVec U hU v v
  exact_mod_cast h

private lemma normSq_stabilizerState {n : ℕ} {s : QState n} (hs : IsStabilizerState s) :
    normSq s = 1 := by
  obtain ⟨U, hU, rfl⟩ := hs
  rw [normSq_unitary_mulVec_c64 U hU.1]
  unfold normSq; rw [Finset.sum_eq_single (fun _ => false)] <;> simp [zeroState]

private lemma normSq_tensorPow (ϕ : QState 1) (hϕ : normSq ϕ = 1) (n : ℕ) :
    normSq (tensorPow ϕ n) = 1 := by
  induction n with
  | zero => simp [normSq, tensorPow]
  | succ n ih =>
    have hsplit : ∑ x : Bits (n + 1), ‖tensorPow ϕ (n + 1) x‖ ^ 2 =
        (∑ b : Bool, ‖ϕ (fun _ => b)‖ ^ 2) * (∑ y : Bits n, ‖tensorPow ϕ n y‖ ^ 2) := by
      rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).symm
        (fun x : Bits (n + 1) => ‖tensorPow ϕ (n + 1) x‖ ^ 2)
        (fun p : Bool × Bits n => ‖ϕ (fun _ => p.1)‖ ^ 2 * ‖tensorPow ϕ n p.2‖ ^ 2) fun x => ?_
      simp only [Fin.consEquiv_symm_apply, tensorPow, Fin.prod_univ_succ, norm_mul, mul_pow]
      rfl
    have h1 : ∑ b : Bool, ‖ϕ (fun _ => b)‖ ^ 2 = 1 := by
      rw [← hϕ, normSq]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm
        (fun b : Bool => ‖ϕ (fun _ => b)‖ ^ 2) (fun x : Bits 1 => ‖ϕ x‖ ^ 2) fun b => by
          congr 2
    rw [normSq, hsplit, h1, one_mul]
    exact ih

/-! ## Section B: Exact 6-state classification of 1-qubit stabilizer states & `stabFid ϕ < 1` -/

private noncomputable def stab1Vec : Fin 6 → QState 1
  | 0 => fun x => if x 0 then 0 else 1
  | 1 => fun x => if x 0 then 1 else 0
  | 2 => fun _ => (1 : ℂ) / Real.sqrt 2
  | 3 => fun x => if x 0 then -((1 : ℂ) / Real.sqrt 2) else (1 : ℂ) / Real.sqrt 2
  | 4 => fun x => if x 0 then Complex.I / Real.sqrt 2 else (1 : ℂ) / Real.sqrt 2
  | 5 => fun x => if x 0 then -(Complex.I / Real.sqrt 2) else (1 : ℂ) / Real.sqrt 2

private noncomputable def xGate1 : Op 1 := pauliMatrix (fun _ => true) (fun _ => false)

private noncomputable def hGate1 : Op 1 :=
  Matrix.of fun y x =>
    if y 0 && x 0 then -((1 : ℂ) / Real.sqrt 2) else (1 : ℂ) / Real.sqrt 2

private noncomputable def sGate1 : Op 1 :=
  Matrix.of fun y x =>
    if y = x then (if x 0 then Complex.I else 1) else 0

private lemma bits1_cases (x : Bits 1) : x = (fun _ => false) ∨ x = (fun _ => true) := by
  cases hx : x 0
  · left; funext i; fin_cases i; exact hx
  · right; funext i; fin_cases i; exact hx

private lemma sum_bits1 {α : Type*} [AddCommMonoid α] (f : Bits 1 → α) :
    (∑ x : Bits 1, f x) = f (fun _ => false) + f (fun _ => true) := by
  have h := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b))
    (fun x => by congr 1; funext i; fin_cases i; rfl)
  rw [h, Fintype.sum_bool, add_comm]

private lemma pauliMatrix1_cases (a b : Bits 1) :
    (a = (fun _ => false) ∧ b = (fun _ => false)) ∨
    (a = (fun _ => true)  ∧ b = (fun _ => false)) ∨
    (a = (fun _ => false) ∧ b = (fun _ => true))  ∨
    (a = (fun _ => true)  ∧ b = (fun _ => true)) := by
  rcases bits1_cases a with rfl | rfl <;> rcases bits1_cases b with rfl | rfl <;> simp

private lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  field_simp; exact h2.symm

private lemma isClifford_xGate1 : IsCliffordUnitary xGate1 := by
  have hX2 : xGate1 * xGate1 = 1 := by
    ext y x
    simp only [Matrix.mul_apply, sum_bits1, xGate1, pauliMatrix, Matrix.of_apply, Matrix.one_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;> simp
  have hXh : star xGate1 = xGate1 := by
    ext y x
    simp only [Matrix.star_apply, xGate1, pauliMatrix, Matrix.of_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;> simp
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr (by rw [hXh, hX2]), ?_⟩
  rintro P ⟨c, a, b, rfl⟩
  rw [hXh, Matrix.mul_smul, Matrix.smul_mul]
  rcases pauliMatrix1_cases a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨c, fun _ => false, fun _ => false, ?_⟩
    congr 1; ext y x
    simp only [Matrix.mul_apply, sum_bits1, xGate1, pauliMatrix, Matrix.of_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;> simp
  · refine ⟨c, fun _ => true, fun _ => false, ?_⟩
    congr 1; ext y x
    simp only [Matrix.mul_apply, sum_bits1, xGate1, pauliMatrix, Matrix.of_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;> simp
  · refine ⟨c + 2, fun _ => false, fun _ => true, ?_⟩
    have hpow : Complex.I ^ ((c + 2 : Fin 4) : ℕ) = -Complex.I ^ (c : ℕ) := by
      fin_cases c <;> simp [pow_succ, Complex.I_sq]
    rw [hpow, neg_smul]
    ext y x
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.mul_apply, sum_bits1, xGate1,
      pauliMatrix, Matrix.of_apply, smul_eq_mul]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;> simp
  · refine ⟨c + 2, fun _ => true, fun _ => true, ?_⟩
    have hpow : Complex.I ^ ((c + 2 : Fin 4) : ℕ) = -Complex.I ^ (c : ℕ) := by
      fin_cases c <;> simp [pow_succ, Complex.I_sq]
    rw [hpow, neg_smul]
    ext y x
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.mul_apply, sum_bits1, xGate1,
      pauliMatrix, Matrix.of_apply, smul_eq_mul]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;> simp

private lemma isClifford_hGate1 : IsCliffordUnitary hGate1 := by
  have hHh : star hGate1 = hGate1 := by
    ext y x
    simp only [Matrix.star_apply, hGate1, Matrix.of_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;>
      simp [Complex.star_def]
  have hH2 : hGate1 * hGate1 = 1 := by
    ext y x
    simp only [Matrix.mul_apply, sum_bits1, hGate1, Matrix.of_apply, Matrix.one_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;>
      simp [inv_sqrt2_sq] <;> norm_num
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr (by rw [hHh, hH2]), ?_⟩
  rintro P ⟨c, a, b, rfl⟩
  rw [hHh, Matrix.mul_smul, Matrix.smul_mul]
  rcases pauliMatrix1_cases a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨c, fun _ => false, fun _ => false, ?_⟩
    congr 1; ext y x
    simp only [Matrix.mul_apply, sum_bits1, hGate1, pauliMatrix, Matrix.of_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;>
      simp [inv_sqrt2_sq] <;> norm_num
  · refine ⟨c, fun _ => false, fun _ => true, ?_⟩
    congr 1; ext y x
    simp only [Matrix.mul_apply, sum_bits1, hGate1, pauliMatrix, Matrix.of_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;>
      simp [inv_sqrt2_sq] <;> norm_num
  · refine ⟨c, fun _ => true, fun _ => false, ?_⟩
    congr 1; ext y x
    simp only [Matrix.mul_apply, sum_bits1, hGate1, pauliMatrix, Matrix.of_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;>
      simp [inv_sqrt2_sq] <;> norm_num
  · refine ⟨c + 2, fun _ => true, fun _ => true, ?_⟩
    have hpow : Complex.I ^ ((c + 2 : Fin 4) : ℕ) = -Complex.I ^ (c : ℕ) := by
      fin_cases c <;> simp [pow_succ, Complex.I_sq]
    rw [hpow, neg_smul]
    ext y x
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.mul_apply, sum_bits1, hGate1,
      pauliMatrix, Matrix.of_apply, smul_eq_mul]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;>
      simp [inv_sqrt2_sq] <;> norm_num

private lemma isClifford_sGate1 : IsCliffordUnitary sGate1 := by
  have hS2 : sGate1 * star sGate1 = 1 := by
    ext y x
    simp only [Matrix.mul_apply, sum_bits1, Matrix.star_apply, sGate1, Matrix.of_apply, Matrix.one_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;>
      simp [Complex.star_def]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr hS2, ?_⟩
  rintro P ⟨c, a, b, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rcases pauliMatrix1_cases a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨c, fun _ => false, fun _ => false, ?_⟩
    congr 1; ext y x
    simp only [Matrix.mul_apply, sum_bits1, Matrix.star_apply, sGate1, pauliMatrix, Matrix.of_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;> simp [Complex.star_def]
  · refine ⟨c + 1, fun _ => true, fun _ => true, ?_⟩
    have hpow : Complex.I ^ ((c + 1 : Fin 4) : ℕ) = Complex.I ^ (c : ℕ) * Complex.I := by
      fin_cases c <;> simp [pow_succ, Complex.I_sq]
    rw [hpow]
    ext y x
    simp only [Matrix.smul_apply, Matrix.mul_apply, sum_bits1, Matrix.star_apply, sGate1,
      pauliMatrix, Matrix.of_apply, smul_eq_mul]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;>
      simp [Complex.star_def] <;> ring
  · refine ⟨c, fun _ => false, fun _ => true, ?_⟩
    congr 1; ext y x
    simp only [Matrix.mul_apply, sum_bits1, Matrix.star_apply, sGate1, pauliMatrix, Matrix.of_apply]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;> simp [Complex.star_def]
  · refine ⟨c + 1, fun _ => true, fun _ => false, ?_⟩
    have hpow : Complex.I ^ ((c + 1 : Fin 4) : ℕ) = Complex.I ^ (c : ℕ) * Complex.I := by
      fin_cases c <;> simp [pow_succ, Complex.I_sq]
    rw [hpow]
    ext y x
    simp only [Matrix.smul_apply, Matrix.mul_apply, sum_bits1, Matrix.star_apply, sGate1,
      pauliMatrix, Matrix.of_apply, smul_eq_mul]
    rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;>
      simp [Complex.star_def] <;> ring

private noncomputable def stab1Gate : Fin 6 → Op 1
  | 0 => 1
  | 1 => xGate1
  | 2 => hGate1
  | 3 => hGate1 * xGate1
  | 4 => sGate1 * hGate1
  | 5 => sGate1 * hGate1 * xGate1

private lemma isClifford_stab1Gate (j : Fin 6) : IsCliffordUnitary (stab1Gate j) := by
  fin_cases j
  · exact ⟨Submonoid.one_mem _, fun P hP => by simpa [stab1Gate] using hP⟩
  · exact isClifford_xGate1
  · exact isClifford_hGate1
  · exact isClifford_mul isClifford_hGate1 isClifford_xGate1
  · exact isClifford_mul isClifford_sGate1 isClifford_hGate1
  · exact isClifford_mul (isClifford_mul isClifford_sGate1 isClifford_hGate1) isClifford_xGate1

private lemma stab1Gate_mulVec_zero (j : Fin 6) :
    stab1Gate j *ᵥ zeroState 1 = stab1Vec j := by
  fin_cases j <;>
  · ext x
    simp only [stab1Gate, stab1Vec, Matrix.mulVec, dotProduct, sum_bits1, zeroState,
      Matrix.mul_apply, Matrix.one_apply, xGate1, hGate1, sGate1, pauliMatrix, Matrix.of_apply]
    rcases bits1_cases x with rfl | rfl <;> simp <;> ring

private lemma isStabilizerState_stab1Vec (j : Fin 6) : IsStabilizerState (stab1Vec j) :=
  ⟨stab1Gate j, isClifford_stab1Gate j, (stab1Gate_mulVec_zero j).symm⟩

private lemma eq_phase_stab1Vec_of_isStabilizerState (s : QState 1) (hs : IsStabilizerState s) :
    ∃ (j : Fin 6) (ζ : ℂ), ‖ζ‖ = 1 ∧ s = ζ • stab1Vec j := by
  obtain ⟨U, hU, rfl⟩ := hs
  have hZ_mem : pauliMatrix (fun _ => false) (fun _ => true) ∈ pauliGroupSet 1 :=
    ⟨0, fun _ => false, fun _ => true, by simp⟩
  obtain ⟨c, a, b, hP⟩ := hU.2 _ hZ_mem
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hU_mul' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hZ0 : pauliMatrix (fun _ => false) (fun _ => true) *ᵥ zeroState 1 = zeroState 1 := by
    ext x; simp only [Matrix.mulVec, dotProduct, sum_bits1, pauliMatrix, Matrix.of_apply, zeroState]
    rcases bits1_cases x with rfl | rfl <;> simp
  have heig : (Complex.I ^ (c : ℕ) • pauliMatrix a b) *ᵥ (U *ᵥ zeroState 1) = U *ᵥ zeroState 1 := by
    rw [← hP, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU_mul', Matrix.mul_one, ← Matrix.mulVec_mulVec, hZ0]
  set v := U *ᵥ zeroState 1
  have hv_norm : normSq v = 1 := normSq_stabilizerState ⟨U, hU, rfl⟩
  have hP_ne_I : ¬ (a = (fun _ => false) ∧ b = (fun _ => false)) := by
    rintro ⟨rfl, rfl⟩
    have hI : pauliMatrix (fun _ => false) (fun _ => false) = (1 : Op 1) := by
      ext y x; simp only [pauliMatrix, Matrix.of_apply, Matrix.one_apply]
      rcases bits1_cases y with rfl | rfl <;> rcases bits1_cases x with rfl | rfl <;> simp
    rw [hI] at hP
    have h2 : pauliMatrix (fun _ => false) (fun _ => true) = Complex.I ^ (c : ℕ) • (1 : Op 1) := by
      calc pauliMatrix (fun _ => false) (fun _ => true)
          = (star U * U) * pauliMatrix (fun _ => false) (fun _ => true) * (star U * U) := by
              rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
        _ = star U * (U * pauliMatrix (fun _ => false) (fun _ => true) * star U) * U := by
              simp only [Matrix.mul_assoc]
        _ = star U * (Complex.I ^ (c : ℕ) • (1 : Op 1)) * U := by rw [hP]
        _ = Complex.I ^ (c : ℕ) • (star U * U) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = Complex.I ^ (c : ℕ) • (1 : Op 1) := by rw [hU_mul']
    have h00 := congrFun (congrFun h2 (fun _ => false)) (fun _ => false)
    have h11 := congrFun (congrFun h2 (fun _ => true)) (fun _ => true)
    simp [pauliMatrix] at h00 h11
    rw [← h00] at h11; norm_num at h11
  set v0 := v (fun _ => false)
  set v1 := v (fun _ => true)
  have hnv : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = 1 := by
    simpa [normSq, sum_bits1, v0, v1] using hv_norm
  have he0 := congrFun heig (fun _ => false)
  have he1 := congrFun heig (fun _ => true)
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, sum_bits1,
    pauliMatrix, Matrix.of_apply] at he0 he1
  rcases pauliMatrix1_cases a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd ⟨rfl, rfl⟩ hP_ne_I
  · simp at he0 he1
    fin_cases c
    · have hv10 : v1 = v0 := by simpa [v0, v1] using he0
      have hnorm : ‖v0 * Real.sqrt 2‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
        have hsq : (‖v0‖ * Real.sqrt 2) ^ 2 = 1 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; rw [hv10] at hnv; linarith
        have hnn : 0 ≤ ‖v0‖ * Real.sqrt 2 := mul_nonneg (norm_nonneg v0) (Real.sqrt_nonneg 2); nlinarith
      refine ⟨2, v0 * Real.sqrt 2, hnorm, ?_⟩
      ext x; rcases bits1_cases x with rfl | rfl
      · simp [stab1Vec, v0]
      · simp only [stab1Vec, Pi.smul_apply, smul_eq_mul, ↓reduceIte]; change v1 = _; rw [hv10]; have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [hsq2]; try ring
    · exfalso
      have h0 : Complex.I * v1 = v0 := by simpa [v0, v1] using he0
      have h1 : Complex.I * v0 = v1 := by simpa [v0, v1] using he1
      have h00 : v0 = 0 := by
        have : -v0 = v0 := by calc -v0 = Complex.I * Complex.I * v0 := by simp [Complex.I_sq]
          _ = Complex.I * (Complex.I * v0) := by ring
          _ = v0 := by rw [h1, h0]
        have : (2 : ℂ) * v0 = 0 := by linear_combination -this
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have h11 : v1 = 0 := by rw [← h1, h00, mul_zero]
      rw [h00, h11] at hnv; norm_num at hnv
    · have hv10 : v1 = -v0 := by
        have h0 : -v1 = v0 := by simpa [v0, v1, Complex.I_sq] using he0
        linear_combination -h0
      have hnorm : ‖v0 * Real.sqrt 2‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
        have hsq : (‖v0‖ * Real.sqrt 2) ^ 2 = 1 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; rw [hv10, norm_neg] at hnv; linarith
        have hnn : 0 ≤ ‖v0‖ * Real.sqrt 2 := mul_nonneg (norm_nonneg v0) (Real.sqrt_nonneg 2); nlinarith
      refine ⟨3, v0 * Real.sqrt 2, hnorm, ?_⟩
      ext x; rcases bits1_cases x with rfl | rfl
      · simp [stab1Vec, v0]
      · simp only [stab1Vec, Pi.smul_apply, smul_eq_mul, ↓reduceIte]; change v1 = _; rw [hv10]; have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [hsq2]; try ring
    · exfalso
      have h0 : -Complex.I * v1 = v0 := by simpa [v0, v1, pow_succ, Complex.I_sq] using he0
      have h1 : -Complex.I * v0 = v1 := by simpa [v0, v1, pow_succ, Complex.I_sq] using he1
      have h00 : v0 = 0 := by
        have : -v0 = v0 := by calc -v0 = (-Complex.I) * (-Complex.I) * v0 := by simp [Complex.I_sq]
          _ = (-Complex.I) * (-Complex.I * v0) := by ring
          _ = v0 := by rw [h1, h0]
        have : (2 : ℂ) * v0 = 0 := by linear_combination -this
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have h11 : v1 = 0 := by rw [← h1, h00, mul_zero]
      rw [h00, h11] at hnv; norm_num at hnv
  · simp at he0 he1
    fin_cases c
    · have hv1 : v1 = 0 := by
        have h1' : -v1 = v1 := by simpa [v1] using he1
        have : (2 : ℂ) * v1 = 0 := by linear_combination -h1'
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hnorm : ‖v0‖ = 1 := by rw [hv1] at hnv; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hnv; nlinarith [norm_nonneg v0]
      refine ⟨0, v0, hnorm, ?_⟩
      ext x; rcases bits1_cases x with rfl | rfl <;> simp [stab1Vec, v0, v1, hv1]
    · exfalso
      have h0 : Complex.I * v0 = v0 := by simpa [v0] using he0
      have h1 : -Complex.I * v1 = v1 := by simpa [v1] using he1
      have hv0 : v0 = 0 := by
        have : (Complex.I - 1) * v0 = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left (by intro h; have := congrArg Complex.im h; simp at this)
      have hv1 : v1 = 0 := by
        have : (-Complex.I - 1) * v1 = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left (by intro h; have := congrArg Complex.im h; simp at this)
      rw [hv0, hv1] at hnv; norm_num at hnv
    · have hv0 : v0 = 0 := by
        have h0' : -v0 = v0 := by simpa [v0, Complex.I_sq] using he0
        have : (2 : ℂ) * v0 = 0 := by linear_combination -h0'
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hnorm : ‖v1‖ = 1 := by rw [hv0] at hnv; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hnv; nlinarith [norm_nonneg v1]
      refine ⟨1, v1, hnorm, ?_⟩
      ext x; rcases bits1_cases x with rfl | rfl <;> simp [stab1Vec, v0, v1, hv0]
    · exfalso
      have h0 : -Complex.I * v0 = v0 := by simpa [v0, pow_succ, Complex.I_sq] using he0
      have h1 : Complex.I * v1 = v1 := by simpa [v1, pow_succ, Complex.I_sq] using he1
      have hv0 : v0 = 0 := by
        have : (-Complex.I - 1) * v0 = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left (by intro h; have := congrArg Complex.im h; simp at this)
      have hv1 : v1 = 0 := by
        have : (Complex.I - 1) * v1 = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left (by intro h; have := congrArg Complex.im h; simp at this)
      rw [hv0, hv1] at hnv; norm_num at hnv
  · simp at he0 he1
    fin_cases c
    · exfalso
      have h0 : -v1 = v0 := by simpa [v0, v1] using he0
      have h1 : v0 = v1 := by simpa [v0, v1] using he1
      have hv0 : v0 = 0 := by
        have : (2 : ℂ) * v0 = 0 := by linear_combination -h0 + h1
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hv1 : v1 = 0 := by rw [← h1, hv0]
      rw [hv0, hv1] at hnv; norm_num at hnv
    · have hv10 : v1 = Complex.I * v0 := by simpa [v0, v1] using he1.symm
      have hnorm : ‖v0 * Real.sqrt 2‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
        have hsq : (‖v0‖ * Real.sqrt 2) ^ 2 = 1 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; rw [hv10, norm_mul, Complex.norm_I, one_mul] at hnv; linarith
        have hnn : 0 ≤ ‖v0‖ * Real.sqrt 2 := mul_nonneg (norm_nonneg v0) (Real.sqrt_nonneg 2); nlinarith
      refine ⟨4, v0 * Real.sqrt 2, hnorm, ?_⟩
      ext x; rcases bits1_cases x with rfl | rfl
      · simp [stab1Vec, v0]
      · simp only [stab1Vec, Pi.smul_apply, smul_eq_mul, ↓reduceIte]; change v1 = _; rw [hv10]; have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [hsq2]; try ring
    · exfalso
      have h0 : v1 = v0 := by simpa [v0, v1, Complex.I_sq] using he0
      have h1 : -v0 = v1 := by simpa [v0, v1, Complex.I_sq] using he1
      have hv0 : v0 = 0 := by
        have : (2 : ℂ) * v0 = 0 := by linear_combination -h0 - h1
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hv1 : v1 = 0 := by rw [h0, hv0]
      rw [hv0, hv1] at hnv; norm_num at hnv
    · have hv10 : v1 = -Complex.I * v0 := by simpa [v0, v1, pow_succ, Complex.I_sq] using he1.symm
      have hnorm : ‖v0 * Real.sqrt 2‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
        have hsq : (‖v0‖ * Real.sqrt 2) ^ 2 = 1 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; rw [hv10, norm_mul, norm_neg, Complex.norm_I, one_mul] at hnv; linarith
        have hnn : 0 ≤ ‖v0‖ * Real.sqrt 2 := mul_nonneg (norm_nonneg v0) (Real.sqrt_nonneg 2); nlinarith
      refine ⟨5, v0 * Real.sqrt 2, hnorm, ?_⟩
      ext x; rcases bits1_cases x with rfl | rfl
      · simp [stab1Vec, v0]
      · simp only [stab1Vec, Pi.smul_apply, smul_eq_mul, ↓reduceIte]; change v1 = _; rw [hv10]; have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [hsq2]; try ring

private lemma normSq_sub_proj {n : ℕ} (u v : QState n) (hu : normSq u = 1) :
    normSq (v - inner u v • u) = normSq v - ‖inner u v‖ ^ 2 := by
  set c := inner u v
  have hns' : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hconj : conj (inner u v) = ∑ x : Bits n, conj (v x) * u x := by
    simp [inner, map_sum, map_mul, mul_comm]
  have hC : (normSq (v - c • u) : ℂ) = ((normSq v - ‖c‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (normSq (v - c • u) : ℂ) = (normSq v : ℂ) - conj c * c - c * conj c +
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (normSq u : ℂ) := by
      simp only [normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum]
      have hterm : ∀ x : Bits n, ((‖v x - c * u x‖ ^ 2 : ℝ) : ℂ) =
          ((‖v x‖ ^ 2 : ℝ) : ℂ) - conj c * (conj (u x) * v x) - c * (conj (v x) * u x) +
          ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖u x‖ ^ 2 : ℝ) : ℂ) := fun x => by
        rw [hns' (v x - c * u x), hns' (v x), hns' c, hns' (u x)]
        simp only [map_sub, map_mul]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change _ = _ - conj c * inner u v - c * conj (inner u v) + _
      rw [hconj]; rfl
    rw [h1, hu, Complex.ofReal_sub, Complex.ofReal_one, hns' c]; ring
  exact_mod_cast hC

private lemma stabFid_lt_one_of_not_stab (ϕ : QState 1) (hϕ : normSq ϕ = 1)
    (hns : ¬ IsStabilizerState ϕ) : stabFid ϕ < 1 := by
  have hlt : ∀ j : Fin 6, ‖inner (stab1Vec j) ϕ‖ ^ 2 < 1 := by
    intro j
    have hu := normSq_stabilizerState (isStabilizerState_stab1Vec j)
    have hdiff := normSq_sub_proj (stab1Vec j) ϕ hu
    rw [hϕ] at hdiff
    have hcs : ‖inner (stab1Vec j) ϕ‖ ^ 2 ≤ 1 := by linarith [normSq_nonneg_c64 (ϕ - inner (stab1Vec j) ϕ • stab1Vec j)]
    rcases lt_or_eq_of_le hcs with hlt' | heq
    · exact hlt'
    · exfalso
      have hzero : normSq (ϕ - inner (stab1Vec j) ϕ • stab1Vec j) = 0 := by linarith
      have hϕeq : ϕ = inner (stab1Vec j) ϕ • stab1Vec j := sub_eq_zero.mp ((normSq_zero_iff_c64 _).mp hzero)
      have hcnorm : ‖inner (stab1Vec j) ϕ‖ = 1 := by nlinarith [norm_nonneg (inner (stab1Vec j) ϕ)]
      exact hns (hϕeq ▸ isStabilizerState_smul_phase (isStabilizerState_stab1Vec j) _ hcnorm)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 6 => ‖inner (stab1Vec j) ϕ‖ ^ 2)
  have hMlt : M < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ => hlt j
  have hle : stabFid ϕ ≤ M := by
    unfold stabFid
    refine csSup_le ⟨‖inner (stab1Vec 0) ϕ‖ ^ 2, stab1Vec 0, isStabilizerState_stab1Vec 0, rfl⟩ ?_
    rintro r ⟨s, hs, rfl⟩
    obtain ⟨j, ζ, hζ, rfl⟩ := eq_phase_stab1Vec_of_isStabilizerState s hs
    have hinner_smul : inner (ζ • stab1Vec j) ϕ = star ζ * inner (stab1Vec j) ϕ := by
      simp [inner, star_mul', Finset.mul_sum, mul_assoc]
    rw [hinner_smul, norm_mul, norm_star, hζ, one_mul]
    exact Finset.le_sup' (f := fun j : Fin 6 => ‖inner (stab1Vec j) ϕ‖ ^ 2) (Finset.mem_univ j)
  linarith

/-! ## Section C: 6-point Bloch inequality (pure polynomial!) -/

private lemma bloch_six_point_bound (a b : ℂ) (B : ℝ)
    (h0 : ‖a‖ ^ 2 ≤ B) (h1 : ‖b‖ ^ 2 ≤ B)
    (hp : ‖(a + b) / Real.sqrt 2‖ ^ 2 ≤ B) (hm : ‖(a - b) / Real.sqrt 2‖ ^ 2 ≤ B)
    (hip : ‖(a - Complex.I * b) / Real.sqrt 2‖ ^ 2 ≤ B)
    (him : ‖(a + Complex.I * b) / Real.sqrt 2‖ ^ 2 ≤ B) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (4 / 3 : ℝ) * B := by
  set ra := a.re; set ia := a.im; set rb := b.re; set ib := b.im
  have hna : ‖a‖ ^ 2 = ra ^ 2 + ia ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnb : ‖b‖ ^ 2 = rb ^ 2 + ib ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdiv2 : ∀ z : ℂ, ‖z / (Real.sqrt 2 : ℂ)‖ ^ 2 = (z.re ^ 2 + z.im ^ 2) / 2 := fun z => by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hdiv2] at hp hm hip him
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add] at hp hm hip him
  rw [hna] at h0 ⊢; rw [hnb] at h1 ⊢
  set S := ra ^ 2 + ia ^ 2 + (rb ^ 2 + ib ^ 2)
  set rz := (ra ^ 2 + ia ^ 2) - (rb ^ 2 + ib ^ 2)
  set rx := 2 * (ra * rb + ia * ib)
  set ry := 2 * (ra * ib - ia * rb)
  have hbloch : rz ^ 2 + rx ^ 2 + ry ^ 2 = S ^ 2 := by dsimp only [S, rz, rx, ry]; ring
  have hz1 : rz ≤ 2 * B - S := by dsimp only [S, rz]; linarith
  have hz2 : -rz ≤ 2 * B - S := by dsimp only [S, rz]; linarith
  have hx1 : rx ≤ 2 * B - S := by
    have : (ra + rb) ^ 2 + (ia + ib) ^ 2 = S + rx := by dsimp only [S, rx]; ring
    linarith
  have hx2 : -rx ≤ 2 * B - S := by
    have : (ra - rb) ^ 2 + (ia - ib) ^ 2 = S - rx := by dsimp only [S, rx]; ring
    linarith
  have hy1 : ry ≤ 2 * B - S := by
    have : (ra + ib) ^ 2 + (ia - rb) ^ 2 = S + ry := by dsimp only [S, ry]; ring
    linarith
  have hy2 : -ry ≤ 2 * B - S := by
    have : (ra - ib) ^ 2 + (ia + rb) ^ 2 = S - ry := by dsimp only [S, ry]; ring
    linarith
  have h2BS_nn : 0 ≤ 2 * B - S := by linarith
  have hsq : S ^ 2 ≤ 3 * (2 * B - S) ^ 2 := by
    have h1s : rz ^ 2 ≤ (2 * B - S) ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg h2BS_nn]; exact abs_le.mpr ⟨by linarith, hz1⟩)
    have h2s : rx ^ 2 ≤ (2 * B - S) ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg h2BS_nn]; exact abs_le.mpr ⟨by linarith, hx1⟩)
    have h3s : ry ^ 2 ≤ (2 * B - S) ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg h2BS_nn]; exact abs_le.mpr ⟨by linarith, hy1⟩)
    linarith
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hsq4 : S ^ 2 ≤ (2 * (2 * B - S)) ^ 2 := by
    have h4 : (2 * (2 * B - S)) ^ 2 = 4 * (2 * B - S) ^ 2 := by ring
    linarith [sq_nonneg (2 * B - S)]
  have hle2 : S ≤ 2 * (2 * B - S) := by
    have habs := sq_le_sq.mp hsq4
    rwa [abs_of_nonneg hS_nn, abs_of_nonneg (by linarith : 0 ≤ 2 * (2 * B - S))] at habs
  linarith

/-! ## Section D: Qubit-0 Clifford lifting & postselection (`stab_postselect_zero`) -/

private def liftQ0 {m : ℕ} (C : Op 1) : Op (m + 1) :=
  Matrix.of fun y x => if Fin.tail y = Fin.tail x then C (fun _ => y 0) (fun _ => x 0) else 0

private lemma bits_cons_eq_iff {m : ℕ} (a₁ a₂ : Bool) (y₁ y₂ : Bits m) :
    (Fin.cons a₁ y₁ : Bits (m + 1)) = (Fin.cons a₂ y₂ : Bits (m + 1)) ↔ a₁ = a₂ ∧ y₁ = y₂ := by
  constructor
  · intro h; exact ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h i.succ⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma bits_eta {m : ℕ} (x : Bits (m + 1)) : Fin.cons (x 0) (Fin.tail x) = x := by
  funext i; refine Fin.cases rfl (fun j => rfl) i

private lemma sum_bits_succ {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Bits (m + 1) → α) :
    (∑ x : Bits (m + 1), f x) = ∑ b : Bool, ∑ y : Bits m, f (Fin.cons b y) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).symm _ _ fun x => ?_
  simp [Fin.consEquiv_symm_apply, bits_eta]

private lemma pauliMatrix_succ {m : ℕ} (a b : Bits (m + 1)) (y x : Bits (m + 1)) :
    pauliMatrix a b y x =
      pauliMatrix (fun _ : Fin 1 => a 0) (fun _ : Fin 1 => b 0) (fun _ => y 0) (fun _ => x 0) *
      pauliMatrix (Fin.tail a) (Fin.tail b) (Fin.tail y) (Fin.tail x) := by
  simp only [pauliMatrix, Matrix.of_apply]
  have hy : (y = fun i => xor (a i) (x i)) ↔
      ((fun _ : Fin 1 => y 0) = fun _ => xor (a 0) (x 0)) ∧
      (Fin.tail y = fun j => xor (Fin.tail a j) (Fin.tail x j)) := by
    constructor
    · intro h; exact ⟨funext fun _ => congrFun h 0, funext fun j => congrFun h j.succ⟩
    · rintro ⟨h0, ht⟩; funext i; refine Fin.cases (congrFun h0 0) (fun j => congrFun ht j) i
  by_cases h0 : (fun _ : Fin 1 => y 0) = fun _ => xor (a 0) (x 0)
  · by_cases ht : Fin.tail y = fun j => xor (Fin.tail a j) (Fin.tail x j)
    · have hall : y = fun i => xor (a i) (x i) := hy.mpr ⟨h0, ht⟩
      have hcard : (Finset.univ.filter (fun i : Fin (m + 1) => b i && x i)).card =
          (if b 0 && x 0 then 1 else 0) + (Finset.univ.filter (fun j : Fin m => Fin.tail b j && Fin.tail x j)).card := by
        rw [Fin.card_filter_univ_succ]
        cases hbx : b 0 && x 0 <;> simp [Fin.tail, add_comm]
      have hcard1 : (Finset.univ.filter (fun _ : Fin 1 => b 0 && x 0)).card =
          if b 0 && x 0 then 1 else 0 := by cases b 0 && x 0 <;> simp
      rw [if_pos hall, if_pos h0, if_pos ht, hcard, hcard1, pow_add]
    · have hall : ¬ (y = fun i => xor (a i) (x i)) := fun h => ht (hy.mp h).2
      simp [hall, ht]
  · have hall : ¬ (y = fun i => xor (a i) (x i)) := fun h => h0 (hy.mp h).1
    simp [hall, h0]

private lemma isClifford_liftQ0 {m : ℕ} {C : Op 1} (hC : IsCliffordUnitary C) :
    IsCliffordUnitary (liftQ0 (m := m) C) := by
  have hC_mem : C * star C = 1 := Matrix.mem_unitaryGroup_iff.mp hC.1
  have hLstar : star (liftQ0 (m := m) C) = liftQ0 (star C) := by
    ext y x; simp only [Matrix.star_apply, liftQ0, Matrix.of_apply]
    by_cases h : Fin.tail x = Fin.tail y
    · simp [h]
    · simp [h, Ne.symm h]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [hLstar]; ext y x
    simp only [Matrix.mul_apply, sum_bits_succ, liftQ0, Matrix.of_apply, Matrix.one_apply,
      Fin.tail_cons, Fin.cons_zero]
    by_cases htail : Fin.tail y = Fin.tail x
    · have hsum : ∀ b : Bool, (∑ z : Bits m,
          (if Fin.tail y = z then C (fun _ => y 0) (fun _ => b) else 0) *
          (if z = Fin.tail x then (star C) (fun _ => b) (fun _ => x 0) else 0)) =
          C (fun _ => y 0) (fun _ => b) * (star C) (fun _ => b) (fun _ => x 0) := by
        intro b
        rw [Finset.sum_eq_single (Fin.tail y)]
        · simp [htail]
        · intro z _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsum]
      have hEntry := congrFun (congrFun hC_mem (fun _ => y 0)) (fun _ => x 0)
      simp only [Matrix.mul_apply, sum_bits1, Matrix.one_apply] at hEntry
      have hLHS : ∑ b : Bool, C (fun _ => y 0) (fun _ => b) * (star C) (fun _ => b) (fun _ => x 0) =
          if (fun _ : Fin 1 => y 0) = (fun _ : Fin 1 => x 0) then 1 else 0 := by
        rw [Fintype.sum_bool, add_comm]; exact hEntry
      rw [hLHS]
      have heq : y = x ↔ (fun _ : Fin 1 => y 0) = (fun _ : Fin 1 => x 0) :=
        ⟨fun h => by rw [h], fun h => by rw [← bits_eta y, ← bits_eta x, htail, congrFun h 0]⟩
      by_cases hyx : y = x <;> simp [hyx, heq.mp, ← heq]
    · have hne : y ≠ x := fun h => htail (by rw [h])
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : Fin.tail y = z
      · have h2 : z ≠ Fin.tail x := fun h => htail (h1.trans h)
        simp [h1, h2]
      · simp [h1]
  · rintro P ⟨c, a, b, rfl⟩
    rw [hLstar, Matrix.mul_smul, Matrix.smul_mul]
    have hP0 : pauliMatrix (fun _ : Fin 1 => a 0) (fun _ : Fin 1 => b 0) ∈ pauliGroupSet 1 :=
      ⟨0, fun _ => a 0, fun _ => b 0, by simp⟩
    obtain ⟨c', a0, b0, hCconj⟩ := hC.2 _ hP0
    refine ⟨c + c', Fin.cons (a0 0) (Fin.tail a), Fin.cons (b0 0) (Fin.tail b), ?_⟩
    have hpow : Complex.I ^ ((c + c' : Fin 4) : ℕ) = Complex.I ^ (c : ℕ) * Complex.I ^ (c' : ℕ) := by
      fin_cases c <;> fin_cases c' <;> simp [pow_add, pow_succ, Complex.I_sq]
    rw [hpow, mul_smul]; congr 1; ext y x
    simp only [Matrix.mul_apply, sum_bits_succ, liftQ0, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.tail_cons, Fin.cons_zero]
    have hinner : ∀ u : Bool, ∀ z : Bits m,
        (∑ v : Bool, ∑ w : Bits m,
          (if Fin.tail y = w then C (fun _ => y 0) (fun _ => v) else 0) *
          pauliMatrix a b (Fin.cons v w) (Fin.cons u z)) *
        (if z = Fin.tail x then (star C) (fun _ => u) (fun _ => x 0) else 0) =
        if z = Fin.tail x then
          (∑ v : Bool, C (fun _ => y 0) (fun _ => v) *
            pauliMatrix (fun _ : Fin 1 => a 0) (fun _ : Fin 1 => b 0) (fun _ => v) (fun _ => u)) *
          (star C) (fun _ => u) (fun _ => x 0) *
          pauliMatrix (Fin.tail a) (Fin.tail b) (Fin.tail y) (Fin.tail x)
        else 0 := by
      intro u z
      by_cases hz : z = Fin.tail x
      · subst hz; simp only [↓reduceIte]
        have hsumw : ∀ v : Bool, (∑ w : Bits m,
            (if Fin.tail y = w then C (fun _ => y 0) (fun _ => v) else 0) *
            pauliMatrix a b (Fin.cons v w) (Fin.cons u (Fin.tail x))) =
            C (fun _ => y 0) (fun _ => v) *
            pauliMatrix (fun _ : Fin 1 => a 0) (fun _ : Fin 1 => b 0) (fun _ => v) (fun _ => u) *
            pauliMatrix (Fin.tail a) (Fin.tail b) (Fin.tail y) (Fin.tail x) := by
          intro v
          rw [Finset.sum_eq_single (Fin.tail y)]
          · rw [if_pos rfl, pauliMatrix_succ]; simp only [Fin.cons_zero, Fin.tail_cons]; ring
          · intro w _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hsumw, ← Finset.sum_mul]; ring
      · simp [hz]
    have hLHS : ∑ u : Bool, ∑ z : Bits m,
        (∑ v : Bool, ∑ w : Bits m,
          (if Fin.tail y = w then C (fun _ => y 0) (fun _ => v) else 0) *
          pauliMatrix a b (Fin.cons v w) (Fin.cons u z)) *
        (if z = Fin.tail x then (star C) (fun _ => u) (fun _ => x 0) else 0) =
        (C * pauliMatrix (fun _ : Fin 1 => a 0) (fun _ : Fin 1 => b 0) * star C) (fun _ => y 0) (fun _ => x 0) *
        pauliMatrix (Fin.tail a) (Fin.tail b) (Fin.tail y) (Fin.tail x) := by
      simp_rw [hinner]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
      congr 1; simp only [Matrix.mul_apply, sum_bits1, Fintype.sum_bool, add_comm]
    rw [hLHS, hCconj]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [pauliMatrix_succ (Fin.cons (a0 0) (Fin.tail a)) (Fin.cons (b0 0) (Fin.tail b)) y x]
    have ha0 : (fun _ : Fin 1 => (Fin.cons (a0 0) (Fin.tail a) : Bits (m + 1)) 0) = a0 := funext fun i => by fin_cases i; rfl
    have hb0 : (fun _ : Fin 1 => (Fin.cons (b0 0) (Fin.tail b) : Bits (m + 1)) 0) = b0 := funext fun i => by fin_cases i; rfl
    rw [ha0, hb0, Fin.tail_cons, Fin.tail_cons]; ring

private def invPermMat {n : ℕ} (f : Bits n → Bits n) : Op n :=
  Matrix.of fun y x => if y = f x then 1 else 0

private lemma isClifford_invPermMat {n : ℕ} (f fT : Bits n → Bits n)
    (hf_inv : ∀ x, f (f x) = x)
    (hf_xor : ∀ a x, f (fun i => xor (a i) (x i)) = fun i => xor (f a i) (f x i))
    (hf_dot : ∀ b x,
      (Finset.univ.filter (fun i => b i && f x i)).card % 2 =
      (Finset.univ.filter (fun i => fT b i && x i)).card % 2) :
    IsCliffordUnitary (invPermMat f) := by
  have hstar : star (invPermMat f) = invPermMat f := by
    ext y x; simp only [Matrix.star_apply, invPermMat, Matrix.of_apply]
    have hiff : x = f y ↔ y = f x := ⟨fun h => by rw [h, hf_inv], fun h => by rw [h, hf_inv]⟩
    by_cases h : x = f y
    · rw [if_pos h, if_pos (hiff.mp h)]; simp
    · rw [if_neg h, if_neg (show y ≠ f x from fun h' => h (hiff.mpr h'))]; simp
  have hmul : invPermMat f * invPermMat f = 1 := by
    ext y x; simp only [Matrix.mul_apply, invPermMat, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (f x)]
    · simp [hf_inv]
    · intro z _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr (by rw [hstar, hmul]), ?_⟩
  rintro P ⟨c, a, b, rfl⟩
  rw [hstar, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨c, f a, fT b, ?_⟩
  congr 1; ext y x
  simp only [Matrix.mul_apply, invPermMat, pauliMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (f y)]
    · simp only [hf_inv, ↓reduceIte, one_mul]
      have hcond : (f y = fun i => xor (a i) (f x i)) ↔ (y = fun i => xor (f a i) (x i)) :=
        ⟨fun h => by have h2 := congrArg f h; rw [hf_inv, hf_xor, hf_inv] at h2; exact h2,
         fun h => by rw [h, hf_xor, hf_inv]⟩
      by_cases hc : y = fun i => xor (f a i) (x i)
      · rw [if_pos (hcond.mpr hc), if_pos hc]
        have hpar : ∀ k₁ k₂ : ℕ, k₁ % 2 = k₂ % 2 → (-1 : ℂ) ^ k₁ = (-1 : ℂ) ^ k₂ := fun k₁ k₂ h => by
          rw [← Nat.div_add_mod k₁ 2, ← Nat.div_add_mod k₂ 2, h, pow_add, pow_add, pow_mul, pow_mul]; simp
        exact hpar _ _ (hf_dot b x)
      · simp [hc, show ¬ (f y = fun i => xor (a i) (f x i)) from fun h => hc (hcond.mp h)]
    · intro w _ hne; simp [show y ≠ f w from fun h => hne (by rw [h, hf_inv])]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma invPermMat_mulVec_zero {n : ℕ} (f : Bits n → Bits n)
    (hf0 : f (fun _ => false) = fun _ => false) :
    invPermMat f *ᵥ zeroState n = zeroState n := by
  ext y; simp only [Matrix.mulVec, dotProduct, invPermMat, Matrix.of_apply, zeroState]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [hf0]
  · intro x _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Parity of a filtered Finset under pointwise `xor`. -/
private lemma card_filter_and_xor {α : Type*} [DecidableEq α] (S : Finset α)
    (b a x : α → Bool) :
    (S.filter (fun j => b j && xor (a j) (x j))).card % 2 =
    ((S.filter (fun j => b j && a j)).card + (S.filter (fun j => b j && x j)).card) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have h1 : ((insert j S).filter (fun i => b i && xor (a i) (x i))).card =
        (if b j && xor (a j) (x j) then 1 else 0) + (S.filter (fun i => b i && xor (a i) (x i))).card := by
      rw [Finset.filter_insert]; by_cases h : (b j && xor (a j) (x j)) = true <;>
        simp [h, Finset.card_insert_of_notMem, hj, add_comm]
    have h2 : ((insert j S).filter (fun i => b i && a i)).card =
        (if b j && a j then 1 else 0) + (S.filter (fun i => b i && a i)).card := by
      rw [Finset.filter_insert]; by_cases h : (b j && a j) = true <;>
        simp [h, Finset.card_insert_of_notMem, hj, add_comm]
    have h3 : ((insert j S).filter (fun i => b i && x i)).card =
        (if b j && x j then 1 else 0) + (S.filter (fun i => b i && x i)).card := by
      rw [Finset.filter_insert]; by_cases h : (b j && x j) = true <;>
        simp [h, Finset.card_insert_of_notMem, hj, add_comm]
    rw [h1, h2, h3]
    set k1 := (S.filter (fun i => b i && xor (a i) (x i))).card
    set k2 := (S.filter (fun i => b i && a i)).card
    set k3 := (S.filter (fun i => b i && x i)).card
    have hih : k1 % 2 = (k2 + k3) % 2 := ih
    cases hb : b j <;> cases ha : a j <;> cases hx : x j <;> simp [hb, ha, hx] <;> omega

private lemma stab_postselect_zero {m : ℕ} (t : QState (m + 1)) (ht : IsStabilizerState t)
    (hzero : ∀ y : Bits m, t (Fin.cons true y) = 0) :
    IsStabilizerState (fun y : Bits m => t (Fin.cons false y)) := by
  obtain ⟨U, hU, rfl⟩ := ht
  have hU_mem : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hU_mem' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  let Z0 : Op (m + 1) := pauliMatrix (fun _ => false) (fun i => decide (i = 0))
  have hZ0_fix : Z0 *ᵥ (U *ᵥ zeroState (m + 1)) = U *ᵥ zeroState (m + 1) := by
    ext x; simp only [Z0, Matrix.mulVec, dotProduct, pauliMatrix, Matrix.of_apply]
    simp only [Bool.false_xor]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      change (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin (m + 1) => decide (i = 0) && x i)).card *
        (U *ᵥ zeroState (m + 1)) x = (U *ᵥ zeroState (m + 1)) x
      cases hx0 : x 0
      · have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => decide (i = 0) && x i) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Bool.and_eq_true, decide_eq_true_eq]
          rintro ⟨rfl, h⟩; rw [hx0] at h; exact Bool.false_ne_true h
        rw [hfilt]; simp
      · have hxeq : x = Fin.cons true (Fin.tail x) := by rw [← hx0]; exact (bits_eta x).symm
        rw [hxeq, hzero, mul_zero]
    · intro y _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZ0_mem : Z0 ∈ pauliGroupSet (m + 1) := ⟨0, fun _ => false, fun i => decide (i = 0), by simp [Z0]⟩
  obtain ⟨c, a, b, hP⟩ := (isClifford_star hU).2 Z0 hZ0_mem
  rw [star_star] at hP
  have hP_fix : (Complex.I ^ (c : ℕ) • pauliMatrix a b) *ᵥ zeroState (m + 1) = zeroState (m + 1) := by
    rw [← hP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hZ0_fix, Matrix.mulVec_mulVec, hU_mem', Matrix.one_mulVec]
  have ha0 : a = fun _ => false := by
    by_contra hne
    have h0 := congrFun hP_fix (fun _ => false)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      pauliMatrix, Matrix.of_apply, zeroState] at h0
    rw [Finset.sum_eq_single (fun _ => false)] at h0
    · have hne' : (fun _ : Fin (m + 1) => false) ≠ a := fun h => hne h.symm
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Bool.xor_false, hne',
        ↓reduceIte, mul_zero, zero_mul] at h0
      exact one_ne_zero h0.symm
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  subst ha0
  have hc0 : c = 0 := by
    have h0 := congrFun hP_fix (fun _ => false)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      pauliMatrix, Matrix.of_apply, zeroState] at h0
    rw [Finset.sum_eq_single (fun _ => false)] at h0
    · simp only [Bool.false_xor, Bool.and_false, Finset.filter_false, Finset.card_empty,
        pow_zero, ↓reduceIte, mul_one] at h0
      fin_cases c
      · rfl
      · simp at h0; exact absurd (congrArg Complex.im h0) (by norm_num)
      · simp [Complex.I_sq] at h0; exact absurd (congrArg Complex.re h0) (by norm_num)
      · simp [pow_succ, Complex.I_sq] at h0; exact absurd (congrArg Complex.im h0) (by norm_num)
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  subst hc0
  simp only [Fin.val_zero, pow_zero, one_smul] at hP
  have hb_ne : ∃ i₀ : Fin (m + 1), b i₀ = true := by
    by_contra hall; push Not at hall
    have hb0 : b = fun _ => false := funext fun i => Bool.eq_false_iff.mpr (hall i)
    rw [hb0] at hP
    have hI : pauliMatrix (fun _ : Fin (m + 1) => false) (fun _ => false) = 1 := by
      ext y x; simp [pauliMatrix, Matrix.one_apply]
    rw [hI] at hP
    have hZ1 : Z0 = 1 := by
      calc Z0 = (U * star U) * Z0 * (U * star U) := by rw [hU_mem, Matrix.one_mul, Matrix.mul_one]
        _ = U * (star U * Z0 * U) * star U := by simp only [Matrix.mul_assoc]
        _ = U * 1 * star U := by rw [hP]
        _ = 1 := by rw [Matrix.mul_one, hU_mem]
    let v1 : Bits (m + 1) := Fin.cons true (fun _ => false)
    have hbad := congrFun (congrFun hZ1 v1) v1
    have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => decide (i = 0) && v1 i) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨And.left, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
    simp only [Z0, pauliMatrix, Matrix.of_apply, Matrix.one_apply_eq, Bool.false_xor, ↓reduceIte,
      hfilt, Finset.card_singleton, pow_one] at hbad
    norm_num at hbad
  obtain ⟨i₀, hi₀⟩ := hb_ne
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let fσ : Bits (m + 1) → Bits (m + 1) := fun x => x ∘ σ
  let b' : Bits (m + 1) := b ∘ σ
  have hb'0 : b' 0 = true := by simp [b', σ, hi₀]
  have hfσ_inv : ∀ x, fσ (fσ x) = x := fun x => funext fun i => by simp [fσ, σ]
  have hfσ_xor : ∀ a' x, fσ (fun i => xor (a' i) (x i)) = fun i => xor (fσ a' i) (fσ x i) := fun _ _ => rfl
  have hfσ_dot : ∀ d x,
      (Finset.univ.filter (fun i => d i && fσ x i)).card % 2 =
      (Finset.univ.filter (fun i => fσ d i && x i)).card % 2 := by
    intro d x; congr 1
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fσ, Function.comp_apply] at hi ⊢
      simpa [σ] using hi
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj; refine ⟨σ j, ?_, by simp [σ]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fσ, Function.comp_apply] at hj ⊢
      simpa [σ] using hj
  have hWσ_clif : IsCliffordUnitary (invPermMat fσ) :=
    isClifford_invPermMat fσ fσ hfσ_inv hfσ_xor hfσ_dot
  let parB : Bits (m + 1) → Bool := fun x =>
    decide ((Finset.univ.filter (fun j => b' j && x j)).card % 2 = 1)
  let fφ : Bits (m + 1) → Bits (m + 1) := fun x i => if i = 0 then parB x else x i
  let fφT : Bits (m + 1) → Bits (m + 1) := fun d i => if b' i then xor (d i) (if i = 0 then false else d 0) else d i
  have hparB_xor : ∀ a' x, parB (fun i => xor (a' i) (x i)) = xor (parB a') (parB x) := by
    intro a' x
    have h := card_filter_and_xor Finset.univ b' a' x
    simp only [parB, h]
    cases h1 : (Finset.univ.filter (fun j => b' j && a' j)).card % 2 == 1 <;>
      cases h2 : (Finset.univ.filter (fun j => b' j && x j)).card % 2 == 1 <;>
      simp_all <;> omega
  have hparB_upd0 : ∀ x, parB (fφ x) = x 0 := by
    intro x
    let e0 : Bits (m + 1) := fun i => if i = 0 then xor (x 0) (parB x) else false
    have hfx : fφ x = fun i => xor (e0 i) (x i) := by
      funext i; by_cases hi : i = 0
      · subst hi; simp [fφ, e0]; cases x 0 <;> cases parB x <;> rfl
      · simp [fφ, e0, hi]
    rw [hfx, hparB_xor]
    have he0 : parB e0 = xor (x 0) (parB x) := by
      have hfilt : Finset.univ.filter (fun j : Fin (m + 1) => b' j && e0 j) =
          if xor (x 0) (parB x) then {0} else ∅ := by
        ext j; by_cases hj : j = 0
        · subst hj; cases hxv : xor (x 0) (parB x) <;> simp [e0, hb'0, hxv]
        · cases hxv : xor (x 0) (parB x) <;> simp [e0, hj]
      simp only [parB, hfilt]; cases xor (x 0) (parB x) <;> simp
    rw [he0]; cases x 0 <;> cases parB x <;> rfl
  have hfφ_inv : ∀ x, fφ (fφ x) = x := fun x => funext fun i => by
    by_cases hi : i = 0
    · subst hi; simp [fφ, hparB_upd0]
    · simp [fφ, hi]
  have hfφ_xor : ∀ a' x, fφ (fun i => xor (a' i) (x i)) = fun i => xor (fφ a' i) (fφ x i) := fun a' x => funext fun i => by
    by_cases hi : i = 0
    · subst hi; simp [fφ, hparB_xor]
    · simp [fφ, hi]
  have hfφ_dot : ∀ d x,
      (Finset.univ.filter (fun i => d i && fφ x i)).card % 2 =
      (Finset.univ.filter (fun i => fφT d i && x i)).card % 2 := by
    intro d x
    have hsplit : ∀ g : Fin (m + 1) → Bool,
        ((Finset.univ : Finset (Fin (m + 1))).filter (fun i => g i = true)).card =
        (if g 0 then 1 else 0) + (((Finset.univ : Finset (Fin (m + 1))).erase 0).filter (fun i => g i = true)).card := by
      intro g
      rw [← Finset.insert_erase (Finset.mem_univ (0 : Fin (m + 1))), Finset.filter_insert]
      by_cases hg : g 0 = true <;> simp [hg, Finset.notMem_erase, add_comm]
    have hL := hsplit (fun i => d i && fφ x i)
    have hR := hsplit (fun i => fφT d i && x i)
    have h0R : fφT d 0 = d 0 := by simp [fφT, hb'0]
    cases hd0 : d 0
    · have hfeq : fφT d = d := funext fun i => by
        by_cases hi : i = 0
        · subst hi; simp [fφT, hb'0, hd0]
        · simp [fφT, hi, hd0]
      rw [hL, hR, hfeq]
      simp only [hd0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add]
      congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor <;> rintro ⟨⟨hne, _⟩, h⟩ <;> exact ⟨⟨hne, Finset.mem_univ _⟩, by simpa [fφ, hne] using h⟩
    · have hstep : ((Finset.univ.erase 0).filter (fun i => fφT d i && x i)).card % 2 =
          (((Finset.univ.erase 0).filter (fun i => d i && x i)).card +
           ((Finset.univ.erase 0).filter (fun i => b' i && x i)).card) % 2 := by
        have heq_f : (Finset.univ.erase 0).filter (fun i => fφT d i && x i) =
            (Finset.univ.erase 0).filter (fun i => x i && xor (d i) (b' i)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor <;> rintro ⟨⟨hne, hmem⟩, h⟩ <;> refine ⟨⟨hne, hmem⟩, ?_⟩ <;>
            · simp only [fφT, hne, ↓reduceIte, hd0] at h ⊢
              cases hb'i : b' i <;> cases hdi : d i <;> cases hxi : x i <;> simp_all
        rw [heq_f, card_filter_and_xor (Finset.univ.erase 0) x d b']
        have hc1 : (Finset.univ.erase 0).filter (fun i => x i && d i) =
            (Finset.univ.erase 0).filter (fun i => d i && x i) := by
          ext i; simp [Bool.and_comm]
        have hc2 : (Finset.univ.erase 0).filter (fun i => x i && b' i) =
            (Finset.univ.erase 0).filter (fun i => b' i && x i) := by
          ext i; simp [Bool.and_comm]
        rw [hc1, hc2]
      have hpar_split := hsplit (fun i => b' i && x i)
      have hpar_eq : (if parB x then 1 else 0) = (Finset.univ.filter (fun i => b' i && x i)).card % 2 := by
        simp only [parB]
        by_cases h : (Finset.univ.filter (fun j => b' j && x j)).card % 2 = 1
        · rw [if_pos (decide_eq_true h)]; exact h.symm
        · rw [if_neg (by rw [decide_eq_true_eq]; exact h)]; omega
      have hE_eq : ((Finset.univ.erase 0).filter (fun i => d i && fφ x i)).card =
          ((Finset.univ.erase 0).filter (fun i => d i && x i)).card := by
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor <;> rintro ⟨⟨hne, _⟩, h⟩ <;> exact ⟨⟨hne, Finset.mem_univ _⟩, by simpa [fφ, hne] using h⟩
      rw [hL, hR, h0R, hd0, hE_eq]
      simp only [Bool.true_and, fφ, ↓reduceIte, hb'0] at hpar_split ⊢
      omega
  have hWφ_clif : IsCliffordUnitary (invPermMat fφ) :=
    isClifford_invPermMat fφ fφT hfφ_inv hfφ_xor hfφ_dot
  let W : Op (m + 1) := invPermMat fσ * invPermMat fφ
  have hW_clif : IsCliffordUnitary W := isClifford_mul hWσ_clif hWφ_clif
  have hW_zero : W *ᵥ zeroState (m + 1) = zeroState (m + 1) := by
    change (invPermMat fσ * invPermMat fφ) *ᵥ zeroState (m + 1) = zeroState (m + 1)
    rw [← Matrix.mulVec_mulVec]
    have hfφ0 : fφ (fun _ => false) = fun _ => false := funext fun i => by
      by_cases hi : i = 0
      · subst hi; simp [fφ, parB]
      · simp [fφ, hi]
    rw [invPermMat_mulVec_zero fφ hfφ0, invPermMat_mulVec_zero fσ rfl]
  let U' : Op (m + 1) := U * W
  have hU'_clif : IsCliffordUnitary U' := isClifford_mul hU hW_clif
  have hU'_zero : U' *ᵥ zeroState (m + 1) = U *ᵥ zeroState (m + 1) := by
    change (U * W) *ᵥ zeroState (m + 1) = U *ᵥ zeroState (m + 1)
    rw [← Matrix.mulVec_mulVec, hW_zero]
  have hU'_comm : U' * Z0 = Z0 * U' := by
    have hWZ : W * Z0 = pauliMatrix (fun _ => false) b * W := by
      ext y x
      simp only [W, Matrix.mul_apply, invPermMat, Z0, pauliMatrix, Matrix.of_apply]
      have hLHS : ∑ z : Bits (m + 1),
          (∑ w : Bits (m + 1), (if y = fσ w then (1 : ℂ) else 0) * (if w = fφ z then 1 else 0)) *
          (if z = fun i => xor false (x i) then
            (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin (m + 1) => decide (i = 0) && x i)).card else 0) =
          (if y = fσ (fφ x) then 1 else 0) * (-1 : ℂ) ^ (if x 0 then 1 else 0) := by
        rw [Finset.sum_eq_single x]
        · simp only [Bool.false_xor, ↓reduceIte]
          congr 1
          · rw [Finset.sum_eq_single (fφ x)]
            · simp
            · intro w _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · congr 1
            have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => decide (i = 0) && x i) =
                if x 0 then {0} else ∅ := by
              ext i; by_cases hi : i = 0
              · subst hi; cases hx0 : x 0 <;> simp [hx0]
              · cases hx0 : x 0 <;> simp [hi]
            rw [hfilt]; cases x 0 <;> simp
        · intro z _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hRHS : ∑ z : Bits (m + 1),
          (if y = fun i => xor false (z i) then
            (-1 : ℂ) ^ (Finset.univ.filter (fun i => b i && z i)).card else 0) *
          (∑ w : Bits (m + 1), (if z = fσ w then (1 : ℂ) else 0) * (if w = fφ x then 1 else 0)) =
          (-1 : ℂ) ^ (Finset.univ.filter (fun i => b i && y i)).card *
          (if y = fσ (fφ x) then 1 else 0) := by
        rw [Finset.sum_eq_single y]
        · simp only [Bool.false_xor, ↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single (fφ x)]
          · simp
          · intro w _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS, hRHS]
      by_cases hy : y = fσ (fφ x)
      · subst hy; simp only [↓reduceIte, one_mul, mul_one]
        have hpar1 := hfσ_dot b (fφ x)
        have hpar2 : (Finset.univ.filter (fun i => b' i && fφ x i)).card % 2 = if x 0 then 1 else 0 := by
          have := hparB_upd0 x; simp only [parB] at this
          cases hx0 : x 0 <;> simp [hx0] at this ⊢ <;> omega
        have hpar : ∀ k₁ k₂ : ℕ, k₁ % 2 = k₂ % 2 → (-1 : ℂ) ^ k₁ = (-1 : ℂ) ^ k₂ := fun k₁ k₂ h => by
          rw [← Nat.div_add_mod k₁ 2, ← Nat.div_add_mod k₂ 2, h, pow_add, pow_add, pow_mul, pow_mul]; simp
        exact hpar _ _ (by rw [hpar1, hpar2]; cases x 0 <;> simp)
      · simp [hy]
    have hWL : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_clif.1
    have hW_conj : star W * pauliMatrix (fun _ => false) b * W = Z0 := by
      calc star W * pauliMatrix (fun _ => false) b * W
          = star W * (pauliMatrix (fun _ => false) b * W) := by rw [Matrix.mul_assoc]
        _ = star W * (W * Z0) := by rw [← hWZ]
        _ = (star W * W) * Z0 := by rw [← Matrix.mul_assoc]
        _ = Z0 := by rw [hWL, Matrix.one_mul]
    have hU'_conj : star U' * Z0 * U' = Z0 := by
      calc star U' * Z0 * U' = star W * (star U * Z0 * U) * W := by simp [U', star_mul, Matrix.mul_assoc]
        _ = star W * pauliMatrix (fun _ => false) b * W := by rw [hP, Matrix.mul_assoc]
        _ = Z0 := hW_conj
    have hU'_R : U' * star U' = 1 := Matrix.mem_unitaryGroup_iff.mp hU'_clif.1
    calc U' * Z0 = U' * (star U' * Z0 * U') := by rw [hU'_conj]
      _ = (U' * star U') * Z0 * U' := by simp only [Matrix.mul_assoc]
      _ = Z0 * U' := by rw [hU'_R, Matrix.one_mul]
  have hU'_off : ∀ (a₁ a₂ : Bool) (y₁ y₂ : Bits m), a₁ ≠ a₂ →
      U' (Fin.cons a₁ y₁) (Fin.cons a₂ y₂) = 0 := by
    intro a₁ a₂ y₁ y₂ hne
    have hEntry := congrFun (congrFun hU'_comm (Fin.cons a₁ y₁)) (Fin.cons a₂ y₂)
    have hZdiag : ∀ (a : Bool) (y : Bits m), Z0 (Fin.cons a y) (Fin.cons a y) = if a then -1 else 1 := by
      intro a y
      have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => decide (i = 0) && (Fin.cons a y : Bits (m + 1)) i) =
          if a then {0} else ∅ := by
        ext i; by_cases hi : i = 0
        · subst hi; cases a <;> simp
        · cases a <;> simp [hi]
      simp only [Z0, pauliMatrix, Matrix.of_apply, Bool.false_xor, ↓reduceIte, hfilt]
      cases a <;> simp
    have hZoff : ∀ z₁ z₂ : Bits (m + 1), z₁ ≠ z₂ → Z0 z₁ z₂ = 0 := fun z₁ z₂ h => by simp [Z0, pauliMatrix, h]
    have hL : (U' * Z0) (Fin.cons a₁ y₁) (Fin.cons a₂ y₂) =
        U' (Fin.cons a₁ y₁) (Fin.cons a₂ y₂) * (if a₂ then -1 else 1) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.cons a₂ y₂)]
      · rw [hZdiag]
      · intro z _ hz; rw [hZoff z _ hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (Z0 * U') (Fin.cons a₁ y₁) (Fin.cons a₂ y₂) =
        (if a₁ then -1 else 1) * U' (Fin.cons a₁ y₁) (Fin.cons a₂ y₂) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.cons a₁ y₁)]
      · rw [hZdiag]
      · intro z _ hz; rw [hZoff _ z hz.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR] at hEntry
    cases a₁ <;> cases a₂
    · exact absurd rfl hne
    · have : (2 : ℂ) * U' (Fin.cons false y₁) (Fin.cons true y₂) = 0 := by simp at hEntry; linear_combination -hEntry
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    · have : (2 : ℂ) * U' (Fin.cons true y₁) (Fin.cons false y₂) = 0 := by simp at hEntry; linear_combination hEntry
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    · exact absurd rfl hne
  let V : Op m := Matrix.of fun y x => U' (Fin.cons false y) (Fin.cons false x)
  have hV_unit : V ∈ Matrix.unitaryGroup (Bits m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext y x
    have hEntry := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU'_clif.1)
      (Fin.cons false y)) (Fin.cons false x)
    simp only [Matrix.mul_apply, sum_bits_succ, Matrix.star_apply, Matrix.one_apply,
      bits_cons_eq_iff, true_and] at hEntry
    rw [Fintype.sum_bool] at hEntry
    have htrue : ∑ z : Bits m, U' (Fin.cons false y) (Fin.cons true z) *
        star (U' (Fin.cons false x) (Fin.cons true z)) = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [hU'_off false true y z (by decide), zero_mul]
    rw [htrue, zero_add] at hEntry
    simpa [V, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hEntry
  have hV_clif : IsCliffordUnitary V := by
    refine ⟨hV_unit, ?_⟩
    rintro P ⟨c, a, b, rfl⟩
    let Ptilde : Op (m + 1) := Complex.I ^ (c : ℕ) • pauliMatrix (Fin.cons false a) (Fin.cons false b)
    obtain ⟨c', a', b', hQ⟩ := hU'_clif.2 Ptilde ⟨c, Fin.cons false a, Fin.cons false b, rfl⟩
    have hPt_off : ∀ (b₁ b₂ : Bool) (y₁ y₂ : Bits m), b₁ ≠ b₂ →
        Ptilde (Fin.cons b₁ y₁) (Fin.cons b₂ y₂) = 0 := by
      intro b₁ b₂ y₁ y₂ hne
      simp only [Ptilde, Matrix.smul_apply, pauliMatrix, Matrix.of_apply, smul_eq_mul]
      have : (Fin.cons b₁ y₁ : Bits (m + 1)) ≠ fun i => xor ((Fin.cons false a : Bits (m + 1)) i) ((Fin.cons b₂ y₂ : Bits (m + 1)) i) := fun h =>
        hne (by simpa using congrFun h 0)
      simp [this]
    have ha'0 : a' 0 = false := by
      by_contra htrue
      have ha'0t : a' 0 = true := by cases h : a' 0 <;> simp_all
      have hLHS0 : (U' * Ptilde * star U') (Fin.cons true (Fin.tail a')) (Fin.cons false (fun _ => false)) = 0 := by
        simp only [Matrix.mul_apply, sum_bits_succ, Matrix.star_apply]
        refine Finset.sum_eq_zero fun b2 _ => Finset.sum_eq_zero fun z2 _ => ?_
        cases b2
        · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun z1 _ => ?_) _
          cases b1
          · exact mul_eq_zero_of_left (hU'_off true false (Fin.tail a') z1 (by decide)) _
          · exact mul_eq_zero_of_right _ (hPt_off true false z1 z2 (by decide))
        · exact mul_eq_zero_of_right _ (by rw [hU'_off false true (fun _ => false) z2 (by decide), star_zero])
      have hEntry := congrFun (congrFun hQ (Fin.cons true (Fin.tail a'))) (Fin.cons false (fun _ => false))
      rw [hLHS0] at hEntry
      simp only [Matrix.smul_apply, pauliMatrix, Matrix.of_apply, smul_eq_mul] at hEntry
      have hmatch : (Fin.cons true (Fin.tail a') : Bits (m + 1)) =
          fun i => xor (a' i) ((Fin.cons false (fun _ => false) : Bits (m + 1)) i) :=
        funext fun i => Fin.cases (by simp [ha'0t]) (fun j => by simp [Fin.tail]) i
      simp only [hmatch, ↓reduceIte] at hEntry
      exact (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ (by norm_num))) hEntry.symm
    refine ⟨c', Fin.tail a', Fin.tail b', ?_⟩
    ext y x
    have hEntry := congrFun (congrFun hQ (Fin.cons false y)) (Fin.cons false x)
    have hLHS : (U' * Ptilde * star U') (Fin.cons false y) (Fin.cons false x) =
        (V * (Complex.I ^ (c : ℕ) • pauliMatrix a b) * star V) y x := by
      simp only [Matrix.mul_apply, sum_bits_succ, Matrix.star_apply, Fintype.sum_bool]
      have ht1 : ∑ z2 : Bits m,
          ((∑ z1 : Bits m, U' (Fin.cons false y) (Fin.cons true z1) * Ptilde (Fin.cons true z1) (Fin.cons true z2)) +
           (∑ z1 : Bits m, U' (Fin.cons false y) (Fin.cons false z1) * Ptilde (Fin.cons false z1) (Fin.cons true z2))) *
          star (U' (Fin.cons false x) (Fin.cons true z2)) = 0 :=
        Finset.sum_eq_zero fun z2 _ => by rw [hU'_off false true _ _ (by decide), star_zero, mul_zero]
      have ht2 : ∀ z2 : Bits m,
          ∑ z1 : Bits m, U' (Fin.cons false y) (Fin.cons true z1) * Ptilde (Fin.cons true z1) (Fin.cons false z2) = 0 :=
        fun z2 => Finset.sum_eq_zero fun z1 _ => by rw [hU'_off false true _ _ (by decide), zero_mul]
      rw [ht1, zero_add]; simp_rw [ht2, zero_add]
      refine Finset.sum_congr rfl fun z2 _ => ?_
      congr 1; refine Finset.sum_congr rfl fun z1 _ => ?_
      congr 1
      simp only [Ptilde, Matrix.smul_apply, smul_eq_mul]; rw [pauliMatrix_succ]; simp only [Fin.cons_zero, Fin.tail_cons]
      have h1 : pauliMatrix (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) (fun _ => false) (fun _ => false) = 1 := by
        simp [pauliMatrix]
      rw [h1, one_mul]
    rw [hLHS] at hEntry; rw [hEntry]
    simp only [Matrix.smul_apply, smul_eq_mul]; rw [pauliMatrix_succ]; simp only [ha'0, Fin.cons_zero, Fin.tail_cons]
    have h1 : pauliMatrix (fun _ : Fin 1 => false) (fun _ : Fin 1 => b' 0) (fun _ => false) (fun _ => false) = 1 := by
      simp [pauliMatrix]
    rw [h1, one_mul]
  refine ⟨V, hV_clif, ?_⟩
  ext y; rw [← hU'_zero]
  simp only [Matrix.mulVec, dotProduct, sum_bits_succ, Fintype.sum_bool, V, Matrix.of_apply]
  have htrue : ∑ z : Bits m, U' (Fin.cons false y) (Fin.cons true z) * zeroState (m + 1) (Fin.cons true z) = 0 :=
    Finset.sum_eq_zero fun z _ => by
      have : Fin.cons true z ≠ fun _ => false := fun h => by have := congrFun h 0; simp at this
      simp [zeroState, this]
  rw [htrue, zero_add]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1; simp only [zeroState]
  have hiff : Fin.cons false z = (fun _ : Fin (m + 1) => false) ↔ z = (fun _ : Fin m => false) :=
    ⟨fun h => funext fun j => by simpa using congrFun h j.succ,
     fun h => funext fun i => Fin.cases rfl (fun j => by simpa using congrFun h j) i⟩
  by_cases hz : z = fun _ => false
  · rw [if_pos (hiff.mpr hz), if_pos hz]
  · rw [if_neg (show (Fin.cons false z : Bits (m + 1)) ≠ (fun _ : Fin (m + 1) => false) from fun h => hz (hiff.mp h)), if_neg hz]

/-! ## Section E: Inductive exponential decay `stabFid (tensorPow ϕ n) ≤ γ^n` -/

private lemma pauliW_zSingle0_mulVec {m : ℕ} (v : QState (m + 1)) (x : Bits (m + 1)) :
    (pauliW (zSingle (0 : Fin (m + 1))) *ᵥ v) x = (if x 0 then -1 else 1) * v x := by
  simp only [Matrix.mulVec, dotProduct, pauliW, zSingle, Matrix.of_apply, Pi.zero_apply]
  rw [Finset.sum_eq_single x]
  · congr 1
    rw [Fin.prod_univ_succ]
    have htail : ∏ i : Fin m, sigma1 0 ((Pi.single (M := fun _ => ZMod 2) (0 : Fin (m + 1)) 1) i.succ) (x i.succ) (x i.succ) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [sigma1, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    rw [htail, mul_one]
    simp only [sigma1, Pi.single_eq_same, add_zero, ↓reduceIte, ZMod.val_zero, zero_mul, pow_zero, one_mul]
    cases hx0 : x 0 <;> simp [hx0, bit, ZMod.val_one]
  · intro y _ hne
    have h0 : ∃ i : Fin (m + 1), bit (x i) ≠ bit (y i) + 0 := by
      by_contra hall; push Not at hall
      apply hne; funext i; have hi := hall i; simp only [add_zero] at hi
      cases hx : x i <;> cases hy : y i <;> simp [hx, hy, bit] at hi ⊢
    obtain ⟨i, hi⟩ := h0
    have hprod : ∏ j : Fin (m + 1), sigma1 0 ((Pi.single (M := fun _ => ZMod 2) (0 : Fin (m + 1)) 1) j) (x j) (y j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [sigma1, hi, ↓reduceIte])
    rw [hprod, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma pauliProj_neg_zSingle0_mulVec {m : ℕ} (v : QState (m + 1)) (x : Bits (m + 1)) :
    (pauliProj (-pauliW (zSingle (0 : Fin (m + 1)))) *ᵥ v) x = if x 0 then 0 else v x := by
  simp only [pauliProj, sub_neg_eq_add, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, pauliW_zSingle0_mulVec]
  cases x 0 <;> simp <;> ring

private lemma pauliProj_zSingle0_mulVec {m : ℕ} (v : QState (m + 1)) (x : Bits (m + 1)) :
    (pauliProj (pauliW (zSingle (0 : Fin (m + 1)))) *ᵥ v) x = if x 0 then v x else 0 := by
  simp only [pauliProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pauliW_zSingle0_mulVec]
  cases x 0 <;> simp <;> ring

/-- For any `(m+1)`-qubit stabilizer state `s`, its `x 0 = false` projection has `normSq ∈ {0, 1, 1/2}`! -/
private lemma normSq_projZ0_trichotomy {m : ℕ} (s : QState (m + 1)) (hs : IsStabilizerState s) :
    normSq (pauliProj (-pauliW (zSingle (0 : Fin (m + 1)))) *ᵥ s) = 0 ∨
    normSq (pauliProj (-pauliW (zSingle (0 : Fin (m + 1)))) *ᵥ s) = 1 ∨
    normSq (pauliProj (-pauliW (zSingle (0 : Fin (m + 1)))) *ᵥ s) = 1 / 2 := by
  obtain ⟨U, hU, rfl⟩ := hs
  let Z0 : Op (m + 1) := pauliW (zSingle (0 : Fin (m + 1)))
  have hZ0_eq : Z0 = pauliMatrix (fun _ => false) (fun i => decide (i = 0)) := by
    ext y x
    have h1 := pauliW_zSingle0_mulVec (fun z => if z = x then 1 else 0) y
    have hL : (Z0 *ᵥ fun z => if z = x then 1 else 0) y = Z0 y x := by
      simp [Matrix.mulVec, dotProduct]
    rw [hL] at h1; rw [h1]
    simp only [pauliMatrix, Matrix.of_apply, Bool.false_xor]
    by_cases hyx : y = x
    · subst hyx
      have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => decide (i = 0) && y i) =
          if y 0 then {0} else ∅ := by
        ext i; by_cases hi : i = 0
        · subst hi; cases hy0 : y 0 <;> simp [hy0]
        · cases hy0 : y 0 <;> simp [hi]
      rw [hfilt]; cases hy0 : y 0 <;> simp [hy0]
    · simp [hyx]
  have hZ0_mem : Z0 ∈ pauliGroupSet (m + 1) := ⟨0, fun _ => false, fun i => decide (i = 0), by simp [hZ0_eq]⟩
  obtain ⟨c, a, b, hP⟩ := (isClifford_star hU).2 Z0 hZ0_mem
  rw [star_star] at hP
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hconj : pauliProj (-Z0) *ᵥ (U *ᵥ zeroState (m + 1)) =
      U *ᵥ ((1 / 2 : ℂ) • (zeroState (m + 1) + (Complex.I ^ (c : ℕ) • pauliMatrix a b) *ᵥ zeroState (m + 1))) := by
    rw [← hP, Matrix.mulVec_smul, Matrix.mulVec_add]
    have hterm : U *ᵥ ((star U * Z0 * U) *ᵥ zeroState (m + 1)) = Z0 *ᵥ (U *ᵥ zeroState (m + 1)) := by
      calc U *ᵥ ((star U * Z0 * U) *ᵥ zeroState (m + 1))
          = (U * (star U * Z0 * U)) *ᵥ zeroState (m + 1) := Matrix.mulVec_mulVec _ _ _
        _ = ((U * star U) * Z0 * U) *ᵥ zeroState (m + 1) := by simp only [Matrix.mul_assoc]
        _ = (Z0 * U) *ᵥ zeroState (m + 1) := by rw [hU_mul, Matrix.one_mul]
        _ = Z0 *ᵥ (U *ᵥ zeroState (m + 1)) := (Matrix.mulVec_mulVec _ _ _).symm
    rw [hterm]
    simp only [pauliProj, sub_neg_eq_add, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rw [hconj, normSq_unitary_mulVec_c64 U hU.1, normSq_smul_c64]
  have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
  rw [hhalf]
  -- Evaluate `(I^c • pauliMatrix a b) *ᵥ zeroState` explicitly: it is `I^c` at `a` and `0` elsewhere!
  have hPm : (Complex.I ^ (c : ℕ) • pauliMatrix a b) *ᵥ zeroState (m + 1) =
      fun x => if x = a then Complex.I ^ (c : ℕ) else 0 := by
    ext x
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      pauliMatrix, Matrix.of_apply, zeroState]
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro y _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hPm]
  by_cases ha : a = fun _ => false
  · subst ha
    have hsum : normSq (zeroState (m + 1) + fun x => if x = (fun _ => false) then Complex.I ^ (c : ℕ) else 0) =
        ‖1 + Complex.I ^ (c : ℕ)‖ ^ 2 := by
      unfold normSq
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp [zeroState]
      · intro x _ hne; simp [zeroState, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    -- Since Z0 is Hermitian and star U * Z0 * U = I^c • pauliMatrix 0 b, I^c ∈ {1, -1}!
    -- Even simpler: fin_cases c! (c=1,3 give ‖1 ± I‖² = 2 -> 1/4 * 2 = 1/2!)
    fin_cases c
    · right; left; norm_num
    · right; right
      have : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      simp [this]; norm_num
    · left; norm_num [Complex.I_sq]
    · right; right
      dsimp only
      have h3 : (1 : ℂ) + Complex.I ^ (3 : ℕ) = 1 - Complex.I := by
        simp [pow_succ, Complex.I_sq]; ring
      have : ‖(1 : ℂ) + Complex.I ^ (3 : ℕ)‖ ^ 2 = 2 := by
        rw [h3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      rw [this]; norm_num
  · -- a ≠ 0: support is disjoint from 0, so normSq = 1 + 1 = 2 -> 1/4 * 2 = 1/2!
    right; right
    have hsum : normSq (zeroState (m + 1) + fun x => if x = a then Complex.I ^ (c : ℕ) else 0) = 2 := by
      unfold normSq
      have hsub : ∀ x : Bits (m + 1),
          ‖(zeroState (m + 1) + fun x => if x = a then Complex.I ^ (c : ℕ) else 0) x‖ ^ 2 =
          (if x = (fun _ => false) then (1 : ℝ) else 0) + (if x = a then 1 else 0) := by
        intro x
        by_cases h0 : x = fun _ => false
        · subst h0; simp [zeroState, Ne.symm ha]
        · by_cases h1 : x = a
          · subst h1; simp [zeroState, h0, norm_pow, Complex.norm_I]
          · simp [zeroState, h0, h1]
      simp_rw [hsub]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
    rw [hsum]; norm_num

private lemma inner_stabFid_le {n : ℕ} (s v : QState n) (hs : IsStabilizerState s) :
    ‖inner s v‖ ^ 2 ≤ stabFid v := by
  unfold stabFid
  refine le_csSup ?_ ⟨s, hs, rfl⟩
  refine ⟨normSq v, ?_⟩
  rintro r ⟨t, ht, rfl⟩
  have hdiff := normSq_sub_proj t v (normSq_stabilizerState ht)
  linarith [normSq_nonneg_c64 (v - inner t v • t)]

private lemma stabFid_tensorPow_le (ϕ : QState 1) (hϕ : normSq ϕ = 1) (γ : ℝ)
    (hγ_fid : stabFid ϕ ≤ γ) (hγ_23 : (2 / 3 : ℝ) ≤ γ) (n : ℕ) :
    stabFid (tensorPow ϕ n) ≤ γ ^ n := by
  have hγ_nn : 0 ≤ γ := by linarith
  induction n with
  | zero =>
    unfold stabFid
    refine csSup_le ⟨‖inner (zeroState 0) (tensorPow ϕ 0)‖ ^ 2, zeroState 0,
      ⟨1, ⟨Submonoid.one_mem _, fun P hP => by simpa using hP⟩, by simp⟩, rfl⟩ ?_
    rintro r ⟨s, hs, rfl⟩
    have hns := normSq_stabilizerState hs
    simp only [normSq, inner, tensorPow, Finset.univ_unique, Finset.sum_singleton, Finset.prod_empty,
      mul_one, norm_star] at hns ⊢
    rw [pow_zero]; exact le_of_eq (by simpa [Complex.star_def, norm_star] using hns)
  | succ m ih =>
    have hγm_nn : 0 ≤ γ ^ m := pow_nonneg hγ_nn m
    unfold stabFid
    refine csSup_le ⟨‖inner (zeroState (m + 1)) (tensorPow ϕ (m + 1))‖ ^ 2, zeroState (m + 1),
      ⟨1, ⟨Submonoid.one_mem _, fun P hP => by simpa using hP⟩, by simp⟩, rfl⟩ ?_
    rintro r ⟨s, hs, rfl⟩
    let s0 : QState m := fun y => s (Fin.cons false y)
    let s1 : QState m := fun y => s (Fin.cons true y)
    let a : ℂ := inner s0 (tensorPow ϕ m)
    let b : ℂ := inner s1 (tensorPow ϕ m)
    have hinner_split : inner s (tensorPow ϕ (m + 1)) =
        ϕ (fun _ => false) * a + ϕ (fun _ => true) * b := by
      simp only [inner, sum_bits_succ, Fintype.sum_bool, tensorPow, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.tail_cons, a, b, s0, s1, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun y _ => by
          simp only [Fin.cons_succ]; ring
      · refine Finset.sum_congr rfl fun y _ => by
          simp only [Fin.cons_succ]; ring
    -- Key per-direction lemma: for each j : Fin 6, rotate qubit 0 by `star (stab1Gate j)` and project onto |0⟩!
    let Z0 : Op (m + 1) := pauliW (zSingle (0 : Fin (m + 1)))
    have hdir : ∀ j : Fin 6,
        ‖inner s (tensorPow ϕ (m + 1))‖ ^ 2 ≤ γ ^ (m + 1) ∨
        ‖stab1Vec j (fun _ => false) * a + stab1Vec j (fun _ => true) * b‖ ^ 2 ≤
          (1 / 2 : ℝ) * γ ^ m := by
      intro j
      let Gj : Op (m + 1) := liftQ0 (star (stab1Gate j))
      have hGj : IsCliffordUnitary Gj := isClifford_liftQ0 (isClifford_star (isClifford_stab1Gate j))
      let sj : QState (m + 1) := Gj *ᵥ s
      have hsj : IsStabilizerState sj := isStabilizerState_clifford_mulVec hGj hs
      -- Compute the `false`-slice of `sj`: it equals `star (u 0) • s0 + star (u 1) • s1`!
      have hrow0 : ∀ b' : Bool, (star (stab1Gate j)) (fun _ => false) (fun _ => b') =
          star (stab1Vec j (fun _ => b')) := by
        intro b'
        have hcol := congrFun (stab1Gate_mulVec_zero j) (fun _ => b')
        simp only [Matrix.mulVec, dotProduct, sum_bits1, zeroState, ↓reduceIte, mul_one,
          b1_ne_tf, mul_zero, add_zero] at hcol
        simp only [Matrix.star_apply, hcol]
      have hsj_false : ∀ y : Bits m, sj (Fin.cons false y) =
          star (stab1Vec j (fun _ => false)) * s0 y + star (stab1Vec j (fun _ => true)) * s1 y := by
        intro y
        simp only [sj, Gj, Matrix.mulVec, dotProduct, sum_bits_succ, liftQ0, Matrix.of_apply,
          Fin.tail_cons, Fin.cons_zero, Fintype.sum_bool]
        have hsum : ∀ b' : Bool, ∑ z : Bits m,
            (if y = z then (star (stab1Gate j)) (fun _ => false) (fun _ => b') else 0) * s (Fin.cons b' z) =
            star (stab1Vec j (fun _ => b')) * s (Fin.cons b' y) := by
          intro b'
          rw [Finset.sum_eq_single y]
          · simp [hrow0]
          · intro z _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum true, hsum false, add_comm]
      -- Apply `lemma_2_9` and `normSq_projZ0_trichotomy` to `sj`!
      have hproj_norm := normSq_projZ0_trichotomy sj hsj
      have h29 := lemma_2_9 (-Z0) ⟨zSingle 0, Or.inr rfl⟩ sj hsj
      rcases hproj_norm with h0 | h1 | hhalf
      · -- normSq(proj sj) = 0 => sj is supported ONLY on x 0 = true => (liftQ0 xGate1) *ᵥ sj is supported on false!
        left
        have hfalse0 : ∀ y : Bits m, sj (Fin.cons false y) = 0 := by
          intro y
          have hz := (normSq_zero_iff_c64 _).mp h0
          have hy := congrFun hz (Fin.cons false y)
          simpa [Z0, pauliProj_neg_zSingle0_mulVec] using hy
        let sX : QState (m + 1) := liftQ0 xGate1 *ᵥ sj
        have hsX : IsStabilizerState sX := isStabilizerState_clifford_mulVec (isClifford_liftQ0 isClifford_xGate1) hsj
        have hsX_zero : ∀ y : Bits m, sX (Fin.cons true y) = 0 := by
          intro y
          simp only [sX, Matrix.mulVec, dotProduct, sum_bits_succ, liftQ0, Matrix.of_apply,
            Fin.tail_cons, Fin.cons_zero, Fintype.sum_bool, xGate1, pauliMatrix]
          have hst : ∑ z : Bits m, (if y = z then (0 : ℂ) else 0) * sj (Fin.cons true z) = 0 := by simp
          have hsf : ∑ z : Bits m, (if y = z then (1 : ℂ) else 0) * sj (Fin.cons false z) = 0 :=
            Finset.sum_eq_zero fun z _ => by rw [hfalse0 z, mul_zero]
          simpa using congrArg₂ (· + ·) hst hsf
        let t' : QState m := fun y => sX (Fin.cons false y)
        have ht' : IsStabilizerState t' := stab_postselect_zero sX hsX hsX_zero
        -- Recover s = (liftQ0 (stab1Gate j * xGate1)) *ᵥ sX = u' ⊗ t'!
        let C' : Op 1 := stab1Gate j * xGate1
        have hC' : IsCliffordUnitary C' := isClifford_mul (isClifford_stab1Gate j) isClifford_xGate1
        let u' : QState 1 := C' *ᵥ zeroState 1
        have hu' : IsStabilizerState u' := ⟨C', hC', rfl⟩
        have hs_prod : ∀ x : Bits (m + 1), s x = u' (fun _ => x 0) * t' (Fin.tail x) := by
          intro x
          have hinv : liftQ0 C' *ᵥ sX = s := by
            have hX2 : xGate1 * xGate1 = 1 := by
              ext a' b'; simp only [Matrix.mul_apply, sum_bits1, xGate1, pauliMatrix, Matrix.of_apply, Matrix.one_apply]
              rcases bits1_cases a' with rfl | rfl <;> rcases bits1_cases b' with rfl | rfl <;> simp
            have hGj_inv : stab1Gate j * star (stab1Gate j) = 1 := Matrix.mem_unitaryGroup_iff.mp (isClifford_stab1Gate j).1
            have hlift_mul : ∀ A B : Op 1, liftQ0 (m := m) A * liftQ0 (m := m) B = liftQ0 (A * B) := by
              intro A B; ext y z
              rw [Matrix.mul_apply, sum_bits_succ]
              simp only [liftQ0, Matrix.of_apply, Fin.tail_cons, Fin.cons_zero]
              by_cases htz : Fin.tail y = Fin.tail z
              · have hs : ∀ b' : Bool, ∑ w : Bits m,
                    (if Fin.tail y = w then A (fun _ => y 0) (fun _ => b') else 0) *
                    (if w = Fin.tail z then B (fun _ => b') (fun _ => z 0) else 0) =
                    A (fun _ => y 0) (fun _ => b') * B (fun _ => b') (fun _ => z 0) := by
                  intro b'; rw [Finset.sum_eq_single (Fin.tail y)]
                  · simp [htz]
                  · intro w _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp_rw [hs]; rw [if_pos htz, Matrix.mul_apply, sum_bits1, Fintype.sum_bool, add_comm]
              · simp only [htz, ↓reduceIte]
                refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun w _ => ?_
                by_cases h1 : Fin.tail y = w
                · simp [h1, show w ≠ Fin.tail z from fun h => htz (h1.trans h)]
                · simp [h1]
            have hlift_one : liftQ0 (m := m) (1 : Op 1) = 1 := by
              ext y z; simp only [liftQ0, Matrix.of_apply, Matrix.one_apply]
              by_cases htz : Fin.tail y = Fin.tail z
              · have heq : y = z ↔ (fun _ : Fin 1 => y 0) = (fun _ : Fin 1 => z 0) :=
                  ⟨fun h => by rw [h], fun h => by rw [← bits_eta y, ← bits_eta z, htz, congrFun h 0]⟩
                by_cases hyz : y = z <;> simp [htz, hyz, heq.mp, ← heq]
              · simp [htz, show y ≠ z from fun h => htz (by rw [h])]
            calc liftQ0 C' *ᵥ sX = (liftQ0 C' * liftQ0 xGate1 * liftQ0 (star (stab1Gate j))) *ᵥ s := by
                    simp only [sX, sj, Gj, Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = liftQ0 (stab1Gate j * (xGate1 * xGate1) * star (stab1Gate j)) *ᵥ s := by
                    simp [C', hlift_mul, Matrix.mul_assoc]
              _ = s := by rw [hX2, Matrix.mul_one, hGj_inv, hlift_one, Matrix.one_mulVec]
          rw [← hinv]
          simp only [Matrix.mulVec, dotProduct, sum_bits_succ, liftQ0, Matrix.of_apply,
            Fin.tail_cons, Fin.cons_zero, Fintype.sum_bool]
          have hst : ∑ z : Bits m, (if Fin.tail x = z then C' (fun _ => x 0) (fun _ => true) else 0) * sX (Fin.cons true z) = 0 :=
            Finset.sum_eq_zero fun z _ => by rw [hsX_zero z, mul_zero]
          have hsf : ∑ z : Bits m, (if Fin.tail x = z then C' (fun _ => x 0) (fun _ => false) else 0) * sX (Fin.cons false z) =
              C' (fun _ => x 0) (fun _ => false) * t' (Fin.tail x) := by
            rw [Finset.sum_eq_single (Fin.tail x)]
            · simp [t']
            · intro z _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hst, zero_add, hsf]
          have hu'eq : u' (fun _ => x 0) = C' (fun _ => x 0) (fun _ => false) := by
            simp [u', Matrix.mulVec, dotProduct, sum_bits1, zeroState]
          rw [hu'eq]
        have hfac : inner s (tensorPow ϕ (m + 1)) = inner u' ϕ * inner t' (tensorPow ϕ m) := by
          unfold inner
          rw [sum_bits_succ, sum_bits1, Fintype.sum_bool, add_comm (conj (u' (fun _ => false)) * ϕ (fun _ => false)), add_mul]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
            simp only [hs_prod, tensorPow, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, map_mul]; ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
            simp only [hs_prod, tensorPow, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, map_mul]; ring
        rw [hfac, norm_mul, mul_pow, pow_succ' γ m]
        have h1' : ‖inner u' ϕ‖ ^ 2 ≤ γ := le_trans (inner_stabFid_le u' ϕ hu') hγ_fid
        have h2' : ‖inner t' (tensorPow ϕ m)‖ ^ 2 ≤ γ ^ m := le_trans (inner_stabFid_le t' (tensorPow ϕ m) ht') ih
        exact mul_le_mul h1' h2' (sq_nonneg _) hγ_nn
      · -- normSq(proj sj) = 1 => sj is supported ONLY on x 0 = false => s = stab1Vec j ⊗ t'!
        left
        have htrue0 : ∀ y : Bits m, sj (Fin.cons true y) = 0 := by
          have hsum_norm : normSq (pauliProj (-Z0) *ᵥ sj) + normSq (pauliProj Z0 *ᵥ sj) = normSq sj := by
            simp only [normSq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [pauliProj_neg_zSingle0_mulVec, pauliProj_zSingle0_mulVec]
            cases x 0 <;> simp
          have hzeroZ : normSq (pauliProj Z0 *ᵥ sj) = 0 := by
            rw [h1, normSq_stabilizerState hsj] at hsum_norm; linarith
          intro y
          have hy := congrFun ((normSq_zero_iff_c64 _).mp hzeroZ) (Fin.cons true y)
          simpa [Z0, pauliProj_zSingle0_mulVec] using hy
        let t' : QState m := fun y => sj (Fin.cons false y)
        have ht' : IsStabilizerState t' := stab_postselect_zero sj hsj htrue0
        have hs_prod : ∀ x : Bits (m + 1), s x = stab1Vec j (fun _ => x 0) * t' (Fin.tail x) := by
          intro x
          have hinv : liftQ0 (stab1Gate j) *ᵥ sj = s := by
            have hGj_inv : stab1Gate j * star (stab1Gate j) = 1 := Matrix.mem_unitaryGroup_iff.mp (isClifford_stab1Gate j).1
            ext z
            simp only [sj, Gj, Matrix.mulVec, dotProduct, sum_bits_succ, liftQ0, Matrix.of_apply,
              Fin.tail_cons, Fin.cons_zero]
            have hstep : ∀ b' : Bool, ∑ w : Bits m,
                (if Fin.tail z = w then stab1Gate j (fun _ => z 0) (fun _ => b') else 0) *
                (∑ c' : Bool, ∑ u : Bits m,
                  (if w = u then (star (stab1Gate j)) (fun _ => b') (fun _ => c') else 0) * s (Fin.cons c' u)) =
                stab1Gate j (fun _ => z 0) (fun _ => b') *
                (∑ c' : Bool, (star (stab1Gate j)) (fun _ => b') (fun _ => c') * s (Fin.cons c' (Fin.tail z))) := by
              intro b'
              rw [Finset.sum_eq_single (Fin.tail z)]
              · simp only [↓reduceIte]; congr 1
                refine Finset.sum_congr rfl fun c' _ => ?_
                rw [Finset.sum_eq_single (Fin.tail z)]
                · simp
                · intro u _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro w _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hstep, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hEntry : ∀ c' : Bool, (∑ b' : Bool, stab1Gate j (fun _ => z 0) (fun _ => b') *
                (star (stab1Gate j)) (fun _ => b') (fun _ => c')) = if z 0 = c' then 1 else 0 := by
              intro c'
              have hE := congrFun (congrFun hGj_inv (fun _ => z 0)) (fun _ => c')
              simp only [Matrix.mul_apply, sum_bits1, Matrix.one_apply] at hE
              rw [Fintype.sum_bool, add_comm, hE]
              have hiff : (fun _ : Fin 1 => z 0) = (fun _ : Fin 1 => c') ↔ z 0 = c' :=
                ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
              by_cases hc : z 0 = c'
              · rw [if_pos (hiff.mpr hc), if_pos hc]
              · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
            have hsimp : ∀ c' : Bool, ∑ b' : Bool,
                stab1Gate j (fun _ => z 0) (fun _ => b') * ((star (stab1Gate j)) (fun _ => b') (fun _ => c') * s (Fin.cons c' (Fin.tail z))) =
                (if z 0 = c' then 1 else 0) * s (Fin.cons c' (Fin.tail z)) := by
              intro c'
              rw [← hEntry c', Finset.sum_mul]
              refine Finset.sum_congr rfl fun b' _ => by ring
            simp_rw [hsimp]
            rw [Finset.sum_eq_single (z 0)]
            · simp [bits_eta]
            · intro c' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← hinv]
          simp only [Matrix.mulVec, dotProduct, sum_bits_succ, liftQ0, Matrix.of_apply,
            Fin.tail_cons, Fin.cons_zero, Fintype.sum_bool]
          have hst : ∑ z : Bits m, (if Fin.tail x = z then stab1Gate j (fun _ => x 0) (fun _ => true) else 0) * sj (Fin.cons true z) = 0 :=
            Finset.sum_eq_zero fun z _ => by rw [htrue0 z, mul_zero]
          have hsf : ∑ z : Bits m, (if Fin.tail x = z then stab1Gate j (fun _ => x 0) (fun _ => false) else 0) * sj (Fin.cons false z) =
              stab1Gate j (fun _ => x 0) (fun _ => false) * t' (Fin.tail x) := by
            rw [Finset.sum_eq_single (Fin.tail x)]
            · simp [t']
            · intro z _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hst, zero_add, hsf]
          have hu : stab1Vec j (fun _ => x 0) = stab1Gate j (fun _ => x 0) (fun _ => false) := by
            rw [← stab1Gate_mulVec_zero j]
            simp [Matrix.mulVec, dotProduct, sum_bits1, zeroState]
          rw [hu]
        have hfac : inner s (tensorPow ϕ (m + 1)) = inner (stab1Vec j) ϕ * inner t' (tensorPow ϕ m) := by
          unfold inner
          rw [sum_bits_succ, sum_bits1, Fintype.sum_bool, add_comm (conj (stab1Vec j (fun _ => false)) * ϕ (fun _ => false)), add_mul]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
            simp only [hs_prod, tensorPow, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, map_mul]; ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
            simp only [hs_prod, tensorPow, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, map_mul]; ring
        rw [hfac, norm_mul, mul_pow, pow_succ' γ m]
        have h1' : ‖inner (stab1Vec j) ϕ‖ ^ 2 ≤ γ :=
          le_trans (inner_stabFid_le (stab1Vec j) ϕ (isStabilizerState_stab1Vec j)) hγ_fid
        have h2' : ‖inner t' (tensorPow ϕ m)‖ ^ 2 ≤ γ ^ m := le_trans (inner_stabFid_le t' (tensorPow ϕ m) ht') ih
        exact mul_le_mul h1' h2' (sq_nonneg _) hγ_nn
      · -- normSq(proj sj) = 1/2! By lemma_2_9, proj sj = lam • t with ‖lam‖² = 1/2 and t = |0⟩ ⊗ t'!
        right
        rcases h29 with hzero29 | ⟨lam, t, ht, hproj_eq, _⟩
        · rw [hzero29] at hhalf; simp [normSq] at hhalf
        · have hlam_sq : ‖lam‖ ^ 2 = 1 / 2 := by
            have hns := congrArg normSq hproj_eq
            rw [hhalf, normSq_smul_c64, normSq_stabilizerState ht, mul_one] at hns
            exact hns.symm
          have hlam_ne : lam ≠ 0 := by intro h; rw [h] at hlam_sq; norm_num at hlam_sq
          have ht_zero : ∀ y : Bits m, t (Fin.cons true y) = 0 := by
            intro y
            have hy := congrFun hproj_eq (Fin.cons true y)
            simp only [Z0, pauliProj_neg_zSingle0_mulVec, Fin.cons_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hy
            exact (mul_eq_zero.mp hy.symm).resolve_left hlam_ne
          let t' : QState m := fun y => t (Fin.cons false y)
          have ht' : IsStabilizerState t' := stab_postselect_zero t ht ht_zero
          -- Notice: `inner (fun y => sj (Fin.cons false y)) (tensorPow ϕ m) = star lam * inner t' (tensorPow ϕ m)`!
          have hslice_eq : (fun y : Bits m => sj (Fin.cons false y)) = lam • t' := by
            funext y
            have hy := congrFun hproj_eq (Fin.cons false y)
            simpa [Z0, pauliProj_neg_zSingle0_mulVec, t'] using hy
          have hinner_eq : stab1Vec j (fun _ => false) * a + stab1Vec j (fun _ => true) * b =
              conj lam * inner t' (tensorPow ϕ m) := by
            have h1 : inner (fun y : Bits m => sj (Fin.cons false y)) (tensorPow ϕ m) =
                conj lam * inner t' (tensorPow ϕ m) := by
              rw [hslice_eq]; simp [inner, map_mul, Finset.mul_sum, mul_assoc]
            rw [← h1]
            simp only [inner, hsj_false, a, b, s0, s1, map_add, map_mul, Complex.star_def,
              Complex.conj_conj, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
          rw [hinner_eq, norm_mul, mul_pow, Complex.norm_conj, hlam_sq]
          have h2' : ‖inner t' (tensorPow ϕ m)‖ ^ 2 ≤ γ ^ m := le_trans (inner_stabFid_le t' (tensorPow ϕ m) ht') ih
          linarith
    -- Now combine all 6 directions: if ANY j gives `left`, we are done; otherwise all 6 give `right`!
    by_cases hdone : ‖inner s (tensorPow ϕ (m + 1))‖ ^ 2 ≤ γ ^ (m + 1)
    · exact hdone
    · have hall : ∀ j : Fin 6, ‖stab1Vec j (fun _ => false) * a + stab1Vec j (fun _ => true) * b‖ ^ 2 ≤
          (1 / 2 : ℝ) * γ ^ m := fun j => (hdir j).resolve_left hdone
      have hb0 : ‖a‖ ^ 2 ≤ (1 / 2 : ℝ) * γ ^ m := by simpa [stab1Vec] using hall 0
      have hb1 : ‖b‖ ^ 2 ≤ (1 / 2 : ℝ) * γ ^ m := by simpa [stab1Vec] using hall 1
      have hbp : ‖(a + b) / Real.sqrt 2‖ ^ 2 ≤ (1 / 2 : ℝ) * γ ^ m := by
        have h := hall 2; simp [stab1Vec] at h
        have heq : (a + b) / Real.sqrt 2 = (Real.sqrt 2 : ℂ)⁻¹ * a + (Real.sqrt 2 : ℂ)⁻¹ * b := by ring
        rw [heq]; simpa [one_div] using h
      have hbm : ‖(a - b) / Real.sqrt 2‖ ^ 2 ≤ (1 / 2 : ℝ) * γ ^ m := by
        have h := hall 3; simp [stab1Vec] at h
        have heq : (a - b) / Real.sqrt 2 = (Real.sqrt 2 : ℂ)⁻¹ * a + -((Real.sqrt 2 : ℂ)⁻¹ * b) := by ring
        rw [heq]; simpa [one_div] using h
      have hbip : ‖(a + Complex.I * b) / Real.sqrt 2‖ ^ 2 ≤ (1 / 2 : ℝ) * γ ^ m := by
        have h := hall 4; simp [stab1Vec] at h
        have heq : (a + Complex.I * b) / Real.sqrt 2 = (Real.sqrt 2 : ℂ)⁻¹ * a + (Complex.I / Real.sqrt 2) * b := by ring
        rw [heq]; simpa [one_div] using h
      have hbim : ‖(a - Complex.I * b) / Real.sqrt 2‖ ^ 2 ≤ (1 / 2 : ℝ) * γ ^ m := by
        have h := hall 5; simp [stab1Vec] at h
        have heq : (a - Complex.I * b) / Real.sqrt 2 = (Real.sqrt 2 : ℂ)⁻¹ * a + -(Complex.I / Real.sqrt 2 * b) := by ring
        rw [heq]; simpa [one_div] using h
      have hbloch := bloch_six_point_bound a b ((1 / 2 : ℝ) * γ ^ m) hb0 hb1 hbp hbm hbim hbip
      -- 2-term Cauchy-Schwarz: |ϕ(0)a + ϕ(1)b|² ≤ (|ϕ(0)|² + |ϕ(1)|²)(|a|² + |b|²) = |a|² + |b|²!
      have hcs : ‖ϕ (fun _ => false) * a + ϕ (fun _ => true) * b‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        have hϕ1 : ‖ϕ (fun _ => false)‖ ^ 2 + ‖ϕ (fun _ => true)‖ ^ 2 = 1 := by
          simpa [normSq, sum_bits1] using hϕ
        have htri := norm_add_le (ϕ (fun _ => false) * a) (ϕ (fun _ => true) * b)
        rw [norm_mul, norm_mul] at htri
        have hsq1 : ‖ϕ (fun _ => false) * a + ϕ (fun _ => true) * b‖ ^ 2 ≤
            (‖ϕ (fun _ => false)‖ * ‖a‖ + ‖ϕ (fun _ => true)‖ * ‖b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq2 : (‖ϕ (fun _ => false)‖ * ‖a‖ + ‖ϕ (fun _ => true)‖ * ‖b‖) ^ 2 ≤
            (‖ϕ (fun _ => false)‖ ^ 2 + ‖ϕ (fun _ => true)‖ ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
          nlinarith [sq_nonneg (‖ϕ (fun _ => false)‖ * ‖b‖ - ‖ϕ (fun _ => true)‖ * ‖a‖)]
        rw [hϕ1, one_mul] at hsq2; linarith
      rw [hinner_split, pow_succ γ m]
      have h23 : (4 / 3 : ℝ) * ((1 / 2 : ℝ) * γ ^ m) ≤ γ ^ m * γ := by nlinarith
      linarith

/-! ## Section F: `tState` and `corollary_6_4` -/

private lemma normSq_tState : normSq tState = 1 := by
  rw [normSq, sum_bits1]
  simp only [tState, Bool.false_eq_true, ↓reduceIte, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : ‖Complex.exp (Real.pi / 4 * Complex.I)‖ = 1 := by
    rw [show (Real.pi : ℂ) / 4 * Complex.I = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; rfl]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, one_pow]; norm_num

private lemma not_isStabilizerState_tState : ¬ IsStabilizerState tState := by
  intro hs
  obtain ⟨j, ζ, hζ, hj⟩ := eq_phase_stab1Vec_of_isStabilizerState tState hs
  have h0 := congrFun hj (fun _ => false)
  have h1 := congrFun hj (fun _ => true)
  simp only [tState, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] at h0 h1
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hexp4 : (Complex.exp (Real.pi * Complex.I / 4)) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul]
    have : ((4 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  fin_cases j
  · simp [stab1Vec, hsq2, Complex.exp_ne_zero] at h1
  · simp [stab1Vec, hsq2] at h0
  · simp [stab1Vec, hsq2] at h0 h1
    rw [h0, one_mul] at h1
    have he : Complex.exp (Real.pi * Complex.I / 4) = 1 := by field_simp [hsq2] at h1; exact h1
    rw [he, one_pow] at hexp4; norm_num at hexp4
  · simp [stab1Vec, hsq2] at h0 h1
    rw [h0, one_mul] at h1
    have he : Complex.exp (Real.pi * Complex.I / 4) = -1 := by field_simp [hsq2] at h1; linear_combination h1
    rw [he] at hexp4; norm_num at hexp4
  · simp [stab1Vec, hsq2] at h0 h1
    rw [h0, one_mul] at h1
    have he : Complex.exp (Real.pi * Complex.I / 4) = Complex.I := by field_simp [hsq2] at h1; exact h1
    rw [he] at hexp4; norm_num [pow_succ, Complex.I_sq] at hexp4
  · simp [stab1Vec, hsq2] at h0 h1
    rw [h0, one_mul] at h1
    have he : Complex.exp (Real.pi * Complex.I / 4) = -Complex.I := by field_simp [hsq2] at h1; linear_combination h1
    rw [he] at hexp4; norm_num [pow_succ, Complex.I_sq] at hexp4


/-- Every unit `n`-qubit vector has stabilizer fidelity at least `2^{-n}` (via computational basis states). -/
private lemma stabFid_ge_inv_two_pow {n : ℕ} (v : QState n) (hv : normSq v = 1) :
    ((2 : ℝ) ^ n)⁻¹ ≤ stabFid v := by
  have hcard : (Fintype.card (Bits n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Bits]
  have hsum : ∑ x : Bits n, ‖v x‖ ^ 2 = 1 := hv
  have hex : ∃ x : Bits n, ((2 : ℝ) ^ n)⁻¹ ≤ ‖v x‖ ^ 2 := by
    by_contra hall; push Not at hall
    have hlt : ∑ x : Bits n, ‖v x‖ ^ 2 < ∑ _x : Bits n, ((2 : ℝ) ^ n)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hall x
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hlt
    have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [mul_inv_cancel₀ hne] at hlt
    linarith
  obtain ⟨x, hx⟩ := hex
  -- Computational basis state `|x⟩ = pauliMatrix x 0 *ᵥ zeroState n` is a stabilizer state!
  let Ux : Op n := pauliMatrix x (fun _ => false)
  have hUx_clif : IsCliffordUnitary Ux := by
    have hstar : star Ux = Ux := by
      ext y z; simp only [Matrix.star_apply, Ux, pauliMatrix, Matrix.of_apply, Bool.false_and,
        Finset.filter_false, Finset.card_empty, pow_zero]
      have hiff : z = (fun i => xor (x i) (y i)) ↔ y = (fun i => xor (x i) (z i)) :=
        ⟨fun h => funext fun i => by have hi := congrFun h i; cases hx' : x i <;> cases hy' : y i <;> cases hz' : z i <;> simp_all,
         fun h => funext fun i => by have hi := congrFun h i; cases hx' : x i <;> cases hy' : y i <;> cases hz' : z i <;> simp_all⟩
      by_cases h : z = fun i => xor (x i) (y i)
      · rw [if_pos h, if_pos (hiff.mp h)]; simp
      · rw [if_neg h, if_neg (show y ≠ fun i => xor (x i) (z i) from fun h' => h (hiff.mpr h'))]; simp
    have hmul : Ux * Ux = 1 := by
      ext y z; simp only [Matrix.mul_apply, Ux, pauliMatrix, Matrix.of_apply, Matrix.one_apply,
        Bool.false_and, Finset.filter_false, Finset.card_empty, pow_zero]
      rw [Finset.sum_eq_single (fun i => xor (x i) (z i))]
      · simp only [↓reduceIte, mul_one]
        have hiff : y = (fun i => xor (x i) (xor (x i) (z i))) ↔ y = z := by
          have : (fun i => xor (x i) (xor (x i) (z i))) = z := funext fun i => by cases x i <;> cases z i <;> rfl
          rw [this]
        by_cases h : y = z <;> simp [h, hiff.mp, ← hiff]
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr (by rw [hstar, hmul]), ?_⟩
    rintro P ⟨c, a, b, rfl⟩
    rw [hstar, Matrix.mul_smul, Matrix.smul_mul]
    -- Ux * pauliMatrix a b * Ux = (-1)^{b·x} pauliMatrix a b!
    let k : ℕ := (Finset.univ.filter (fun i => b i && x i)).card
    let dc : Fin 4 := if k % 2 = 0 then 0 else 2
    refine ⟨c + dc, a, b, ?_⟩
    have hpow : Complex.I ^ ((c + dc : Fin 4) : ℕ) = Complex.I ^ (c : ℕ) * (-1 : ℂ) ^ k := by
      have hpar : (-1 : ℂ) ^ k = if k % 2 = 0 then 1 else -1 := by
        rw [← Nat.div_add_mod k 2, pow_add, pow_mul]; norm_num
        cases hk : k % 2 with
        | zero => simp
        | succ m =>
          have : m = 0 := by omega
          subst this; simp
      rw [hpar]
      by_cases hk : k % 2 = 0
      · simp only [dc, hk, ↓reduceIte, add_zero, mul_one]
      · simp only [dc, hk, ↓reduceIte, mul_neg, mul_one]
        fin_cases c <;> simp [pow_succ, Complex.I_sq]
    rw [hpow, mul_smul]; congr 1; ext y z
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Ux, pauliMatrix, Matrix.of_apply,
      Bool.false_and, Finset.filter_false, Finset.card_empty, pow_zero]
    rw [Finset.sum_eq_single (fun i => xor (x i) (z i))]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (fun i => xor (x i) (y i))]
      · simp only [↓reduceIte, one_mul]
        have hcond : (fun i => xor (x i) (y i)) = (fun i => xor (a i) (xor (x i) (z i))) ↔
            y = fun i => xor (a i) (z i) := by
          constructor
          · intro h; funext i; have hi := congrFun h i; cases hx' : x i <;> cases hy' : y i <;> cases ha' : a i <;> cases hz' : z i <;> simp_all
          · intro h; funext i; have hi := congrFun h i; cases hx' : x i <;> cases hy' : y i <;> cases ha' : a i <;> cases hz' : z i <;> simp_all
        by_cases hc : y = fun i => xor (a i) (z i)
        · have hxx : y = fun i => xor (x i) (xor (x i) (y i)) := funext fun i => by cases x i <;> cases y i <;> rfl
          rw [if_pos hxx, if_pos (hcond.mpr hc), if_pos hc]
          simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero, one_mul, mul_one]
          rw [← pow_add]
          have hpar : ∀ k₁ k₂ : ℕ, k₁ % 2 = k₂ % 2 → (-1 : ℂ) ^ k₁ = (-1 : ℂ) ^ k₂ := fun k₁ k₂ h => by
            rw [← Nat.div_add_mod k₁ 2, ← Nat.div_add_mod k₂ 2, h, pow_add, pow_add, pow_mul, pow_mul]; simp
          exact hpar _ _ (card_filter_and_xor Finset.univ b x z)
        · simp [hc, show ¬ ((fun i => xor (x i) (y i)) = fun i => xor (a i) (xor (x i) (z i))) from fun h => hc (hcond.mp h)]
      · intro w _ hne; simp [show y ≠ fun i => xor (x i) (w i) from fun h => hne (by
          funext i; have hi := congrFun h i; cases x i <;> cases y i <;> cases w i <;> simp_all)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let sx : QState n := Ux *ᵥ zeroState n
  have hsx : IsStabilizerState sx := ⟨Ux, hUx_clif, rfl⟩
  have hsx_val : sx = fun y => if y = x then 1 else 0 := by
    ext y; simp only [sx, Ux, Matrix.mulVec, dotProduct, pauliMatrix, Matrix.of_apply, zeroState,
      Bool.false_and, Finset.filter_false, Finset.card_empty, pow_zero]
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro z _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinner : inner sx v = v x := by
    rw [hsx_val]; simp [inner]
  calc ((2 : ℝ) ^ n)⁻¹ ≤ ‖v x‖ ^ 2 := hx
    _ = ‖inner sx v‖ ^ 2 := by rw [hinner]
    _ ≤ stabFid v := inner_stabFid_le sx v hsx

/-- Corollary 6.4 (Magic-state tensor powers; arXiv:2610.06819v1, p. 21). -/
theorem corollary_6_4 :
    (∀ ϕ : QState 1, normSq ϕ = 1 → ¬ IsStabilizerState ϕ → ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (approxRank δ (tensorPow ϕ n) : ℝ)) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (approxRank δ (tensorPow tState n) : ℝ)) := by
  have hpart1 : ∀ ϕ : QState 1, normSq ϕ = 1 → ¬ IsStabilizerState ϕ → ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (approxRank δ (tensorPow ϕ n) : ℝ) := by
    intro ϕ hϕ hns δ hδ0 hδ1
    obtain ⟨c₀, hc₀, hcor62, _⟩ := corollary_6_2
    have hfid_lt : stabFid ϕ < 1 := stabFid_lt_one_of_not_stab ϕ hϕ hns
    set γ : ℝ := max (stabFid ϕ) (2 / 3)
    have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hγ_lt1 : γ < 1 := max_lt hfid_lt (by norm_num)
    have h1γ_gt1 : 1 < 1 / γ := (one_lt_div hγ_pos).mpr hγ_lt1
    set α : ℝ := Real.logb 2 (1 / γ)
    have hα_pos : 0 < α := Real.logb_pos (by norm_num) h1γ_gt1
    have h1δ_pos : 0 < 1 - δ ^ 2 := by nlinarith
    have h1δ_le1 : 1 - δ ^ 2 ≤ 1 := by nlinarith
    -- Pick N large enough so N ≥ 2, (α / 2) * N ≥ 1, and (α / 2) * N + logb 2 (1 - δ²) ≥ 0!
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 2 (max (2 / α) ((2 - 2 * Real.logb 2 (1 - δ ^ 2)) / α)))
    refine ⟨c₀ * α ^ 2 / 8, by positivity, N₀, fun n hn => ?_⟩
    have hnR : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) hN₀.le) hnR
    have hαn : (2 - 2 * Real.logb 2 (1 - δ ^ 2)) / α ≤ (n : ℝ) :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN₀.le) hnR
    have hαn2 : 2 / α ≤ (n : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN₀.le) hnR
    have hαn_mul : 2 - 2 * Real.logb 2 (1 - δ ^ 2) ≤ α * (n : ℝ) := by
      rw [div_le_iff₀ hα_pos] at hαn; linarith
    have hαn_ge2 : 2 ≤ α * (n : ℝ) := by
      rwa [div_le_iff₀ hα_pos, mul_comm] at hαn2
    have hnorm_n : normSq (tensorPow ϕ n) = 1 := normSq_tensorPow ϕ hϕ n
    have hfid_ub : stabFid (tensorPow ϕ n) ≤ γ ^ n :=
      stabFid_tensorPow_le ϕ hϕ γ (le_max_left _ _) (le_max_right _ _) n
    have hfid_lb : ((2 : ℝ) ^ n)⁻¹ ≤ stabFid (tensorPow ϕ n) :=
      stabFid_ge_inv_two_pow (tensorPow ϕ n) hnorm_n
    have hfid_pos : 0 < stabFid (tensorPow ϕ n) := lt_of_lt_of_le (by positivity) hfid_lb
    set L : ℝ := Real.logb 2 ((1 - δ ^ 2) / stabFid (tensorPow ϕ n))
    have hL_ge : (α / 2) * (n : ℝ) ≤ L := by
      have hdiv_ge : (1 - δ ^ 2) * (1 / γ) ^ n ≤ (1 - δ ^ 2) / stabFid (tensorPow ϕ n) := by
        rw [one_div, inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left h1δ_pos.le hfid_pos hfid_ub
      have hlog_ge : Real.logb 2 ((1 - δ ^ 2) * (1 / γ) ^ n) ≤ L :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_ge
      rw [Real.logb_mul h1δ_pos.ne' (by positivity), Real.logb_pow] at hlog_ge
      linarith
    have hL_ge1 : 1 ≤ L := by linarith
    have hL_le_n : L ≤ (n : ℝ) := by
      have hdiv_le : (1 - δ ^ 2) / stabFid (tensorPow ϕ n) ≤ (2 : ℝ) ^ n := by
        rw [div_le_iff₀ hfid_pos]
        calc 1 - δ ^ 2 ≤ 1 := h1δ_le1
          _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
          _ ≤ (2 : ℝ) ^ n * stabFid (tensorPow ϕ n) := mul_le_mul_of_nonneg_left hfid_lb (by positivity)
      have hlog_le : L ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_le
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_le
    have hlog_n_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by linarith)
    have hlog1L_pos : 0 < Real.logb 2 (1 + L) := Real.logb_pos (by norm_num) (by linarith)
    have hlog1L_le : Real.logb 2 (1 + L) ≤ 2 * Real.logb 2 (n : ℝ) := by
      have h1 : 1 + L ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h1
      rwa [Real.logb_pow, Nat.cast_ofNat] at h2
    have h62 := hcor62 n (tensorPow ϕ n) hnorm_n δ hδ0 hδ1 L rfl hL_ge1
    have hnum : (c₀ * α ^ 2 / 4) * (n : ℝ) ^ 2 ≤ c₀ * L ^ 2 := by
      have hsq : ((α / 2) * (n : ℝ)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
      have hmul := mul_le_mul_of_nonneg_left hsq hc₀.le
      linarith
    calc (c₀ * α ^ 2 / 8) * (n : ℝ) ^ 2 / Real.logb 2 (n : ℝ)
        = ((c₀ * α ^ 2 / 4) * (n : ℝ) ^ 2) / (2 * Real.logb 2 (n : ℝ)) := by ring
      _ ≤ (c₀ * L ^ 2) / (2 * Real.logb 2 (n : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ c₀ * L ^ 2 / Real.logb 2 (1 + L) :=
          div_le_div_of_nonneg_left (by positivity) hlog1L_pos hlog1L_le
      _ ≤ (approxRank δ (tensorPow ϕ n) : ℝ) := h62
  exact ⟨hpart1, fun δ hδ0 hδ1 => hpart1 tState normSq_tState not_isStabilizerState_tState δ hδ0 hδ1⟩



end StabExtentRank

theorem solution :
    (∀ ϕ : StabilizerRank.QState 1, StabExtentRank.normSq ϕ = 1 → ¬ StabilizerRank.IsStabilizerState ϕ →
      ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (StabExtentRank.approxRank δ (StabExtentRank.tensorPow ϕ n) : ℝ)) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (StabExtentRank.approxRank δ (StabExtentRank.tensorPow StabExtentRank.tState n) : ℝ)) :=
  StabExtentRank.corollary_6_4
