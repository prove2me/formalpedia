-- Prove2me | solution 1 for IntersubjGPT.quantum_inclusions
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:25:28.696266+00:00
-- url     : https://prove2.me/submissions/64de3a8f-c253-4385-a5e5-6aec3e841272

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum
import Theorems.hex_9a.hex_6f.Thm_IntersubjGPT_theorem_3

open IntersubjGPT
open scoped InnerProductSpace

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator `T` with `Re⟨T x, x⟩ = 0` kills `x` (via `T = √T √T`). -/
private lemma qi_pos_apply_eq_zero {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H}
    (hx : RCLike.re ⟪T x, x⟫_ℂ = 0) : T x = 0 := by
  set R := CFC.sqrt T with hRdef
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT
  have hR : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have h1 : ⟪T x, x⟫_ℂ = ⟪R x, R x⟫_ℂ := by
    rw [← hRR, ContinuousLinearMap.mul_apply]
    exact hR.isSymmetric (R x) x
  have h2 : R x = 0 := by
    rw [h1, inner_self_eq_norm_sq] at hx
    simpa using hx
  rw [← hRR, ContinuousLinearMap.mul_apply, h2, map_zero]

/-- `0 ≤ b ≤ a` implies `ker a ⊆ ker b`. -/
private lemma qi_ker_le {a b : H →L[ℂ] H} (hb : 0 ≤ b) (hba : b ≤ a) :
    LinearMap.ker (a : H →ₗ[ℂ] H) ≤ LinearMap.ker (b : H →ₗ[ℂ] H) := by
  intro x hx
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
  apply qi_pos_apply_eq_zero hb
  have h1 : 0 ≤ RCLike.re ⟪b x, x⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive b).mp hb).re_inner_nonneg_left x
  have h2 : 0 ≤ RCLike.re ⟪(a - b) x, x⟫_ℂ :=
    ((ContinuousLinearMap.le_def b a).mp hba).re_inner_nonneg_left x
  simp only [ContinuousLinearMap.sub_apply, hx, zero_sub, inner_neg_left, map_neg] at h2
  linarith


/-- Cauchy–Schwarz inequality for the positive form `(u, z) ↦ ⟨a u, z⟩`. -/
private lemma qi_cs {a : H →L[ℂ] H} (ha : 0 ≤ a) (u z : H) :
    ‖⟪a u, z⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪a u, u⟫_ℂ * RCLike.re ⟪a z, z⟫_ℂ := by
  set R := CFC.sqrt a with hRdef
  have hRR : R * R = a := CFC.sqrt_mul_sqrt_self a ha
  have hR : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)
  have e1 : ∀ y y' : H, ⟪a y, y'⟫_ℂ = ⟪R y, R y'⟫_ℂ := by
    intro y y'
    rw [← hRR, ContinuousLinearMap.mul_apply]
    exact hR.isSymmetric (R y) y'
  rw [e1 u z, e1 u u, e1 z z, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  have h := norm_inner_le_norm (𝕜 := ℂ) (R u) (R z)
  have h0 : 0 ≤ ‖⟪R u, R z⟫_ℂ‖ := norm_nonneg _
  calc ‖⟪R u, R z⟫_ℂ‖ ^ 2 ≤ (‖R u‖ * ‖R z‖) ^ 2 := by gcongr
    _ = ‖R u‖ ^ 2 * ‖R z‖ ^ 2 := by ring


/-- For `0 ≤ a ≤ 1`, the operator `a - a²` is positive. -/
private lemma qi_sub_sq_nonneg {a : H →L[ℂ] H} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ a - a * a := by
  have hapos := (ContinuousLinearMap.nonneg_iff_isPositive a).mp ha0
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha0
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have hsym : (a - a * a : H →L[ℂ] H).IsSymmetric := by
    have hsq : IsSelfAdjoint (a * a) := by simpa [pow_two] using hsa.pow 2
    have h2 : IsSelfAdjoint (a - a * a) := hsa.sub hsq
    exact h2.isSymmetric
  refine ⟨hsym, fun z => ?_⟩
  show 0 ≤ RCLike.re ⟪(a - a * a) z, z⟫_ℂ
  have e1 : ⟪(a * a) z, z⟫_ℂ = ⟪a z, a z⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply]
    exact hsa.isSymmetric (a z) z
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub, e1, inner_self_eq_norm_sq]
  -- `‖a z‖² ≤ Re⟨a z, z⟩` by Cauchy–Schwarz and `a ≤ 1`
  have hcs := qi_cs ha0 z (a z)
  have hle : RCLike.re ⟪a (a z), a z⟫_ℂ ≤ ‖a z‖ ^ 2 := by
    have h1 := ((ContinuousLinearMap.le_def a 1).mp ha1).re_inner_nonneg_left (a z)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      map_sub, inner_self_eq_norm_sq] at h1
    linarith
  have hz0 : 0 ≤ RCLike.re ⟪a z, z⟫_ℂ := hapos.re_inner_nonneg_left z
  have hn : ‖⟪a z, a z⟫_ℂ‖ = ‖a z‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hn] at hcs
  -- `‖a z‖⁴ ≤ Re⟨a z, z⟩ ‖a z‖²`
  have h4 : (‖a z‖ ^ 2) ^ 2 ≤ RCLike.re ⟪a z, z⟫_ℂ * ‖a z‖ ^ 2 := by
    calc (‖a z‖ ^ 2) ^ 2 ≤ RCLike.re ⟪a z, z⟫_ℂ * RCLike.re ⟪a (a z), a z⟫_ℂ := hcs
      _ ≤ RCLike.re ⟪a z, z⟫_ℂ * ‖a z‖ ^ 2 := by gcongr
  by_cases hz : ‖a z‖ ^ 2 = 0
  · rw [hz]; linarith
  · have hpos : 0 < ‖a z‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    have : ‖a z‖ ^ 2 ≤ RCLike.re ⟪a z, z⟫_ℂ := by
      by_contra hcon
      push_neg at hcon
      have := mul_lt_mul_of_pos_right hcon hpos
      nlinarith
    linarith

end General

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [Fintype X] (A : X → H →L[ℂ] H) (hA : IsPOVM A) :
    (IsElementwiseSharp (qEffects H) 1 A → IsCompletelyIntersubjective (qEffects H) 1 A) ∧
      (IsCompletelyIntersubjective (qEffects H) 1 A →
        A ∈ Set.extremePoints ℝ (Meas (qEffects H) 1 X)) ∧
      (IsCompletelyIntersubjective (qEffects H) 1 A ↔ IsPVM A) ∧
      (IsElementwiseSharp (qEffects H) 1 A ↔ IsPVM A) := by
  classical
  have h3 : IsPVM A ↔ IsCompletelyIntersubjective (qEffects H) 1 A := theorem_3 A hA
  have hA0 : ∀ y, 0 ≤ A y := fun y => (hA.1 y).1
  have hA1 : ∀ y, A y ≤ 1 := fun y => (hA.1 y).2
  have hcompl : ∀ x, ∑ y ∈ Finset.univ.erase x, A y = 1 - A x := by
    intro x
    rw [← hA.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), add_sub_cancel_left]
  -- elementwise sharp ⇔ PVM
  have hES : IsElementwiseSharp (qEffects H) 1 A ↔ IsPVM A := by
    constructor
    · intro hsh
      refine ⟨hA, fun x => ?_⟩
      set a := A x with ha
      have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg (hA0 x)
      have hb0 : 0 ≤ a - a * a := qi_sub_sq_nonneg (hA0 x) (hA1 x)
      have hba : a - a * a ≤ a := by
        rw [sub_le_self_iff]
        have := star_mul_self_nonneg a
        rwa [hsa.star_eq] at this
      have hb1 : a - a * a ≤ 1 - a := by
        rw [← sub_nonneg]
        have e : 1 - a - (a - a * a) = star (1 - a) * (1 - a) := by
          rw [((IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hsa).star_eq]
          noncomm_ring
        rw [e]
        exact star_mul_self_nonneg _
      have hle := hsh x 0 1 (by decide) (a - a * a) ⟨hb0, hba.trans (hA1 x)⟩
        (by simp only [Matrix.cons_val_zero]; exact hba)
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact hb1)
      rw [sub_self, zero_smul] at hle
      have hz : a - a * a = 0 := le_antisymm hle hb0
      rw [sub_eq_zero] at hz
      exact ⟨hz.symm, hsa⟩
    · intro hPVM x
      set p := A x with hp
      have hidem : p * p = p := (hPVM.2 x).isIdempotentElem
      -- an effect below `p` and `1 - p` vanishes
      have key : ∀ b : H →L[ℂ] H, 0 ≤ b → b ≤ p → b ≤ 1 - p → b = 0 := by
        intro b hb0 hbp hbq
        have hk1 := qi_ker_le hb0 hbp
        have hk2 := qi_ker_le hb0 hbq
        refine ContinuousLinearMap.ext fun z => ?_
        have hz : z = p z + (1 - p) z := by
          rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]; abel
        have h1 : p z ∈ LinearMap.ker ((1 - p : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.one_apply, ← ContinuousLinearMap.mul_apply, hidem, sub_self]
        have h2 : (1 - p) z ∈ LinearMap.ker ((p : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.one_apply, map_sub, ← ContinuousLinearMap.mul_apply, hidem,
            sub_self]
        have e1 := hk2 h1
        have e2 := hk1 h2
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at e1 e2
        rw [hz, map_add, e1, e2, add_zero, ContinuousLinearMap.zero_apply]
      intro i j hij b hb hbi hbj
      rw [sub_self, zero_smul]
      have hb0 : 0 ≤ b := hb.1
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hbi hbj
        exact (key b hb0 hbi hbj).le
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hbi hbj
        exact (key b hb0 hbj hbi).le
      · exact absurd rfl hij
  -- PVM ⇒ extreme point
  have hext : IsPVM A → A ∈ Set.extremePoints ℝ (Meas (qEffects H) 1 X) := by
    intro hPVM
    refine ⟨hA, ?_⟩
    intro B hB C hC hseg
    obtain ⟨s, t, hs, ht, _, hsum⟩ := hseg
    have hidem : ∀ y, A y * A y = A y := fun y => (hPVM.2 y).isIdempotentElem
    have hsaA : ∀ y, IsSelfAdjoint (A y) := fun y => (hPVM.2 y).isSelfAdjoint
    -- distinct elements of a PVM are orthogonal
    have horth : ∀ x x', x ≠ x' → A x' * A x = 0 := by
      intro x x' hxx'
      have hle : A x' ≤ 1 - A x := by
        rw [← hcompl x]
        exact Finset.single_le_sum (f := A) (fun i _ => hA0 i)
          (Finset.mem_erase.mpr ⟨Ne.symm hxx', Finset.mem_univ x'⟩)
      have hker := qi_ker_le (hA0 x') hle
      refine ContinuousLinearMap.ext fun z => ?_
      have hz : A x z ∈ LinearMap.ker ((1 - A x : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.one_apply, ← ContinuousLinearMap.mul_apply, hidem, sub_self]
      have := hker hz
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at this
      rw [ContinuousLinearMap.mul_apply, this, ContinuousLinearMap.zero_apply]
    -- `B y = A y B y`
    have hBA : ∀ y, B y = A y * B y := by
      intro y
      have hB0 : 0 ≤ B y := (hB.1 y).1
      have hC0 : 0 ≤ C y := (hC.1 y).1
      have hy : s • B y + t • C y = A y := congrFun hsum y
      have hsB0 : 0 ≤ s • B y := smul_nonneg hs.le hB0
      have htC0 : 0 ≤ t • C y := smul_nonneg ht.le hC0
      have hsBle : s • B y ≤ A y := by
        rw [← hy]; exact le_add_of_nonneg_right htC0
      have hker := qi_ker_le hsB0 hsBle
      have hBy : B y = B y * A y := by
        refine ContinuousLinearMap.ext fun z => ?_
        have hm : (1 - A y) z ∈ LinearMap.ker ((A y : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.one_apply, map_sub, ← ContinuousLinearMap.mul_apply, hidem,
            sub_self]
        have := hker hm
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smul_apply,
          smul_eq_zero] at this
        rcases this with h | h
        · exact absurd h hs.ne'
        · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub,
            sub_eq_zero] at h
          rw [ContinuousLinearMap.mul_apply]
          exact h
      have hsaB : IsSelfAdjoint (B y) := IsSelfAdjoint.of_nonneg hB0
      calc B y = star (B y) := hsaB.star_eq.symm
        _ = star (B y * A y) := by rw [← hBy]
        _ = star (A y) * star (B y) := star_mul _ _
        _ = A y * B y := by rw [(hsaA y).star_eq, hsaB.star_eq]
    funext x
    have hsumB : ∑ y, B y = 1 := hB.2
    calc B x = A x * B x := hBA x
      _ = ∑ y, A x * B y := by
          rw [Finset.sum_eq_single x]
          · intro y _ hyx
            rw [hBA y, ← mul_assoc, horth y x hyx, zero_mul]
          · intro h; exact absurd (Finset.mem_univ x) h
      _ = A x * ∑ y, B y := by rw [Finset.mul_sum]
      _ = A x := by rw [hsumB, mul_one]
  exact ⟨fun h => h3.mp (hES.mp h), fun h => hext (h3.mpr h), h3.symm, hES⟩
