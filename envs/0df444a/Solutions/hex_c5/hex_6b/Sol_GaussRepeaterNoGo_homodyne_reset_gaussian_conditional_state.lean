-- Prove2me | solution 1 for GaussRepeaterNoGo.homodyne_reset_gaussian_conditional_state
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:03:03.558476+00:00
-- url     : https://prove2.me/submissions/090bd5f2-bb2c-4c1b-a840-3ecfb9420cff

import Mathlib
import Definitions.hex_ec.hex_89.Def_GaussRepeaterNoGo_Bosonic
import Theorems.hex_da.hex_9f.Thm_BosonicLearn_husimi_fourier
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity IsTraceClass tensorApply)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)


open scoped ENNReal ComplexOrder
open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion tensorApply IsTraceClassChannel State)

namespace GaussRepeaterNoGo

private theorem realTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def restrictVector {I J : Type} (e : J → I) (he : Function.Injective e) (v : Hilbert I) : Hilbert J :=
  ⟨fun j => v (e j), (memℓp_gen_iff realTwo).mpr (((memℓp_gen_iff realTwo).mp v.property).comp_injective he)⟩

private theorem norm_restrictVector {I J : Type} (e : J → I) (he : Function.Injective e) (v : Hilbert I) :
    ‖restrictVector e he v‖ ≤ ‖v‖ := by
  apply lp.norm_le_of_tsum_le realTwo (norm_nonneg v)
  rw [lp.norm_rpow_eq_tsum realTwo v]
  have hs := (memℓp_gen_iff realTwo).mp v.property
  exact (hs.comp_injective he).tsum_le_tsum_of_inj e he (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => le_rfl) hs

/-- A rectangular corner with injective row and column maps is trace class. -/
theorem traceClass_corner {I J : Type} {X : Matrix I I ℂ} (hX : IsTraceClass X)
    (e f : J → I) (he : Function.Injective e) (hf : Function.Injective f) : IsTraceClass (X.submatrix e f) := by
  obtain ⟨R⟩ := hX
  refine ⟨⟨fun n => restrictVector e he (R.left n), fun n => restrictVector f hf (R.right n), ?_, ?_⟩⟩
  · apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ R.summable
    intro n
    exact mul_le_mul (norm_restrictVector e he (R.left n)) (norm_restrictVector f hf (R.right n))
      (norm_nonneg _) (norm_nonneg _)
  · intro i j
    exact R.coefficients (e i) (f j)

private theorem coefficients_abs_summable {I : Type} {X : Matrix I I ℂ} (R : NuclearExpansion X) (i j : I) :
    Summable (fun n => ‖R.left n i * star (R.right n j)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) R.summable
  rw [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) (R.left n) i)
    (lp.norm_apply_le_norm (by norm_num) (R.right n) j) (norm_nonneg _) (norm_nonneg _)

theorem traceClass_scalar {I : Type} (c : ℂ) {X : Matrix I I ℂ} (hX : IsTraceClass X) : IsTraceClass (c • X) := by
  obtain ⟨R⟩ := hX
  refine ⟨⟨fun n => c • R.left n, R.right, ?_, ?_⟩⟩
  · simpa only [norm_smul, mul_assoc] using R.summable.mul_left ‖c‖
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply, R.coefficients, mul_assoc]
    rw [tsum_mul_left]

set_option maxHeartbeats 1400000 in
theorem traceClass_add {I : Type} {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (X + Y) := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  let e := Equiv.natSumNatEquivNat
  refine ⟨⟨fun n => Sum.elim R.left S.left (e.symm n), fun n => Sum.elim R.right S.right (e.symm n), ?_, ?_⟩⟩
  · let a : ℕ ⊕ ℕ → ℝ := fun n => ‖Sum.elim R.left S.left n‖ * ‖Sum.elim R.right S.right n‖
    have ha : Summable a := Summable.sum a R.summable S.summable
    change Summable (a ∘ e.symm)
    exact (e.symm.summable_iff).mpr ha
  · intro i j
    rw [← e.tsum_eq]
    simp only [Equiv.symm_apply_apply, Matrix.add_apply, R.coefficients, S.coefficients]
    let a : ℕ ⊕ ℕ → ℂ := fun n => Sum.elim R.left S.left n i * star (Sum.elim R.right S.right n j)
    have hR : Summable (a ∘ Sum.inl) := (coefficients_abs_summable R i j).of_norm
    have hS : Summable (a ∘ Sum.inr) := (coefficients_abs_summable S i j).of_norm
    exact (Summable.tsum_sum hR hS).symm

theorem traceClass_zero {I : Type} : IsTraceClass (0 : Matrix I I ℂ) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, ?_, ?_⟩⟩ <;> simp

theorem traceClass_single {I : Type} [DecidableEq I] (u v : I) (a : ℂ) :
    IsTraceClass (Matrix.single u v a) := by
  let b : Hilbert I := lp.single 2 u a
  let c : Hilbert I := lp.single 2 v 1
  refine ⟨⟨fun n => if n = 0 then b else 0, fun n => if n = 0 then c else 0, ?_, ?_⟩⟩
  · apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro n hn
    by_contra! h0
    have hn0 : n ≠ 0 := by simpa using h0
    exact hn (by simp [hn0])
  · intro i j
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    by_cases hi : i = u
    · subst i
      by_cases hj : j = v
      · subst j
        simp [Matrix.single_apply, b, c]
      · simp [Matrix.single_apply, b, c, hj, Ne.symm hj]
    · by_cases hj : j = v
      · subst j
        simp [Matrix.single_apply, b, c, hi, Ne.symm hi]
      · simp [Matrix.single_apply, b, c, hi, Ne.symm hi, hj, Ne.symm hj]

theorem traceClass_sum {A I : Type} (s : Finset A) (M : A → Matrix I I ℂ)
    (h : ∀ a ∈ s, IsTraceClass (M a)) : IsTraceClass (∑ a ∈ s, M a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (traceClass_zero (I := I))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact traceClass_add (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

set_option maxHeartbeats 1400000 in
private theorem tensorVector_summable {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    Summable (fun p : I × J => ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal) := by
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hU : Summable (fun i : I => ‖u i‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff realTwo).mp u.property
  have hV : Summable (fun j : J => ‖v j‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff realTwo).mp v.property
  exact hU.mul_of_nonneg hV
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)

private def tensorVector {I J : Type} (u : Hilbert I) (v : Hilbert J) : Hilbert (I × J) :=
  ⟨fun p => u p.1 * v p.2, (memℓp_gen_iff realTwo).mpr (tensorVector_summable u v)⟩

private theorem norm_tensorVector_le {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    ‖tensorVector u v‖ ≤ ‖u‖ * ‖v‖ := by
  apply lp.norm_le_of_tsum_le realTwo (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ∑' p : I × J, ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal ≤ (‖u‖ * ‖v‖) ^ (2 : ℝ≥0∞).toReal
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), lp.norm_rpow_eq_tsum realTwo]
  have hU := (memℓp_gen_iff realTwo).mp u.property
  have hV := (memℓp_gen_iff realTwo).mp v.property
  apply le_of_eq
  symm
  apply tsum_mul_tsum_of_summable_norm
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hU
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hV

/-- The coefficientwise tensor product of two trace-class matrices is trace class. -/
theorem traceClass_tensor {I J : Type} {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff X Y) := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  let appL (n : ℕ × ℕ) := tensorVector (R.left n.1) (S.left n.2)
  let appR (n : ℕ × ℕ) := tensorVector (R.right n.1) (S.right n.2)
  refine ⟨⟨appL ∘ Nat.pairEquiv.symm, appR ∘ Nat.pairEquiv.symm,?_,?_⟩⟩
  · let a (n : ℕ × ℕ) := ‖appL n‖ * ‖appR n‖
    change Summable (a ∘ Nat.pairEquiv.symm)
    apply Nat.pairEquiv.symm.summable_iff.mpr
    have h := R.summable.mul_of_nonneg S.summable (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_) h
    change ‖appL n‖ * ‖appR n‖ ≤ (‖R.left n.1‖ * ‖R.right n.1‖) * (‖S.left n.2‖ * ‖S.right n.2‖)
    calc
      _ ≤ (‖R.left n.1‖ * ‖S.left n.2‖) * (‖R.right n.1‖ * ‖S.right n.2‖) :=
        mul_le_mul (norm_tensorVector_le _ _) (norm_tensorVector_le _ _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  · intro i j
    rw [← Nat.pairEquiv.tsum_eq]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    change X i.1 j.1 * Y i.2 j.2 = _
    rw [R.coefficients, S.coefficients, tsum_mul_tsum_of_summable_norm
      (coefficients_abs_summable R i.1 j.1) (coefficients_abs_summable S i.2 j.2)]
    apply tsum_congr
    intro n
    simp [appL, appR, tensorVector]
    ring

private theorem amplify_comp {I J K A : Type} (T : Matrix I I ℂ → Matrix J J ℂ)
    (V : Matrix J J ℂ → Matrix K K ℂ) (X : Matrix (I × A) (I × A) ℂ) :
    tensorApply (V ∘ T) X = tensorApply V (tensorApply T X) := rfl

/-- The trace-class channel predicate is stable under composition. -/
theorem traceClassChannel_comp {I J K : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    {V : Matrix J J ℂ → Matrix K K ℂ} (hT : IsTraceClassChannel T) (hV : IsTraceClassChannel V) :
    IsTraceClassChannel (V ∘ T) := by
  refine ⟨fun X hX => hV.1 _ (hT.1 X hX), ?_, ?_, ?_⟩
  · intro X Y hx hy
    simp only [Function.comp_apply,hT.2.1 X Y hx hy,hV.2.1 _ _ (hT.1 _ hx) (hT.1 _ hy)]
  · intro c X hX
    simp only [Function.comp_apply,hT.2.2.1 c X hX,hV.2.2.1 c _ (hT.1 _ hX)]
  · intro n ρ
    rw [amplify_comp]
    exact hV.2.2.2 n ⟨_,hT.2.2.2 n ρ⟩

end GaussRepeaterNoGo

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass tensorApply)

namespace GaussRepeaterNoGo

noncomputable def recoverChoiCorner {A B : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) : Matrix B B ℂ :=
  fun i j => ∑ u, ∑ v, ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J (u,i) (v,j)

/-- Finite input corners of a trace-class Choi operator produce trace-class outputs, even on an infinite basis. -/
theorem recoverChoiCorner_traceClass {A B : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J) (X : Matrix A A ℂ) :
    IsTraceClass (recoverChoiCorner w J X) := by
  have he : recoverChoiCorner w J X =
      ∑ u : A, ∑ v : A, (((w u : ℂ) * (w v : ℂ))⁻¹ * X u v) •
        J.submatrix (fun i : B => (u,i)) (fun j : B => (v,j)) := by
    ext i j
    simp [recoverChoiCorner, Matrix.sum_apply]
  rw [he]
  apply traceClass_sum
  intro u hu
  apply traceClass_sum
  intro v hv
  apply traceClass_scalar
  exact traceClass_corner hJ _ _ (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq)

private theorem recoverChoi_pos_aux {A B C D : Type} [Fintype A] [Fintype D] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef)
    (X : Matrix (A × C) (A × C) ℂ) (hX : X.PosSemidef) (l : D → B) (r : D → C) :
    Matrix.PosSemidef ((tensorApply (recoverChoiCorner w J) X).submatrix (fun i => (l i,r i)) (fun i => (l i,r i))) := by
  classical
  let Y : Matrix (A × D) (A × D) ℂ := fun a b => J (a.1,l a.2) (b.1,l b.2) * X (a.1,r a.2) (b.1,r b.2)
  have hY : Y.PosSemidef := by
    exact ((hJ.submatrix (fun a : A × D => (a.1,l a.2))).hadamard
      (hX.submatrix (fun a : A × D => (a.1,r a.2))))
  let P : Matrix D (A × D) ℂ := fun i a => if a.2 = i then (w a.1 : ℂ)⁻¹ else 0
  have hP := hY.mul_mul_conjTranspose_same P
  have hPY (i : D) (a : A × D) :
      (P * Y) i a = ∑ u : A, (w u : ℂ)⁻¹ * Y (u,i) a := by
    rw [Matrix.mul_apply]
    simp [P, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_eq']
  have hPt (a : A × D) (j : D) :
      Pᴴ a j = if a.2 = j then (w a.1 : ℂ)⁻¹ else 0 := by
    rw [Matrix.conjTranspose_apply]
    by_cases h : a.2 = j <;> simp [P, h]
  let F : Matrix D D ℂ := (tensorApply (recoverChoiCorner w J) X).submatrix (fun i => (l i,r i)) (fun i => (l i,r i))
  change F.PosSemidef
  suffices he : F = P * Y * Pᴴ by rw [he]; exact hP
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, hPY, hPt, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]
  dsimp [F, tensorApply, recoverChoiCorner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  simp only [Y, _root_.mul_inv_rev]
  ring

/-- Complete positivity of finite-input weighted Choi reconstruction on arbitrary output and ancilla bases. -/
theorem recoverChoiCorner_cp {A B C : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef)
    (X : Matrix (A × C) (A × C) ℂ) (hX : X.PosSemidef) :
    (tensorApply (recoverChoiCorner w J) X).PosSemidef := by
  classical
  let T := tensorApply (recoverChoiCorner w J) X
  have hsub (s : Finset (B × C)) : (T.submatrix (Subtype.val : s → B × C) Subtype.val).PosSemidef :=
    recoverChoi_pos_aux w J hJ X hX (fun i : s => i.val.1) (fun i : s => i.val.2)
  change T.PosSemidef
  refine ⟨?_,?_⟩
  · ext i j
    let s : Finset (B × C) := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (hsub s).isHermitian.apply ⟨i,hi⟩ ⟨j,hj⟩
  · intro x
    have h := (hsub x.support).dotProduct_mulVec_nonneg (fun i : x.support => x i)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using h

end GaussRepeaterNoGo


open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace GaussRepeaterNoGo

private theorem diagonal_norm_summable {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) :
    Summable (fun i => ‖M i i‖) := by
  obtain ⟨R⟩ := hM
  let g : ℕ × I → ℝ := fun z => ‖R.left z.1 z.2‖ * ‖R.right z.1 z.2‖
  have h₂ : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hprod : Summable g := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    refine ⟨fun n => lp.summable_mul h₂ (R.left n) (R.right n),?_⟩
    exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n => lp.tsum_mul_le_mul_norm' h₂ (R.left n) (R.right n)) R.summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hprod.prod_symm.prod
  rw [R.coefficients]
  simpa only [g, Function.comp_apply, Prod.swap_prod_mk, norm_mul, norm_star] using
    (norm_tsum_le_tsum_norm (coefficients_abs_summable R i i))

theorem diagonal_summable {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) :
    Summable (fun i => M i i) := (diagonal_norm_summable hM).of_norm

/-- The exact weighted input marginal of a trace-class Choi corner implies trace preservation. -/
theorem recoverChoiCorner_preserves_trace {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J)
    (htr : ∀ u v, ∑' j : B, J (u,j) (v,j) = if u = v then (w u : ℂ) * (w u : ℂ) else 0)
    (X : Matrix A A ℂ) : ∑' j : B, recoverChoiCorner w J X j j = ∑ u, X u u := by
  classical
  let Y (u v : A) (j : B) := ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J (u,j) (v,j)
  have hs (u v : A) : Summable (Y u v) := (diagonal_summable
    (traceClass_corner hJ (fun i : B => (u,i)) (fun j : B => (v,j))
      (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq))).mul_left _
  have ht (u v : A) : ∑' j, Y u v j = if u = v then X u v else 0 := by
    dsimp [Y]
    rw [tsum_mul_left, htr]
    by_cases h : u = v
    · subst v
      have hw' : (w u : ℂ) ≠ 0 := by exact_mod_cast hw u
      have hn := mul_ne_zero hw' hw'
      rw [if_pos rfl, if_pos rfl, mul_right_comm, inv_mul_cancel₀ hn, one_mul]
    · simp [h]
  change (∑' j, ∑ u : A, ∑ v : A, Y u v j) = ∑ u, X u u
  have hS (u : A) (s : Finset A) : Summable (fun j => ∑ v ∈ s, Y u v j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      simp only [Finset.sum_insert hv]
      exact (hs u v).add ih
  rw [Summable.tsum_finsetSum (fun u _ => hS u Finset.univ)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Summable.tsum_finsetSum (fun v _ => hs u v)]
  simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end GaussRepeaterNoGo


namespace GaussRepeaterNoGo

private theorem complexQuad_posSemidef {I : Type} [Fintype I] (M : Matrix I I ℂ)
    (h : ∀ z, 0 ≤ star z ⬝ᵥ (M *ᵥ z)) : M.PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,h⟩
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro v
  have H : (inner ℂ v (M.toEuclideanLin v)).im = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin_apply]
    rw [dotProduct_comm]
    exact (RCLike.nonneg_iff.mp (h v.ofLp)).2
  have hc := Complex.conj_eq_iff_im.mpr H
  rw [← inner_conj_symm (M.toEuclideanLin v) v]
  simpa using hc.symm

private theorem finsetQuad_submatrix {I : Type} (M : Matrix I I ℂ) (s : Finset I)
    (v : s → ℂ) (z : I → ℂ) (hz : ∀ i : s, z i = v i) :
    star v ⬝ᵥ (M.submatrix (Subtype.val : s → I) Subtype.val *ᵥ v) =
      ∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j := by
  calc
    _ = ∑ i : s, ∑ j : s, star (z i) * M i j * z j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, hz, Finset.mul_sum, mul_assoc]
    _ = ∑ i : s, ∑ j ∈ s, star (z i) * M i j * z j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_coe_sort s (fun j => star (z i) * M i j * z j)
    _ = _ := Finset.sum_coe_sort s (fun i => ∑ j ∈ s, star (z i) * M i j * z j)

theorem finite_quad_posSemidef {I : Type} {M : Matrix I I ℂ}
    (hM : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).re) : M.PosSemidef := by
  classical
  have hsub (s : Finset I) : (M.submatrix (Subtype.val : s → I) Subtype.val).PosSemidef := by
    apply complexQuad_posSemidef
    intro v
    let z (i : I) := if h : i ∈ s then v ⟨i,h⟩ else 0
    rw [finsetQuad_submatrix M s v z (fun i => dif_pos i.property)]
    exact RCLike.nonneg_iff.mpr ⟨(hM s z).2,(hM s z).1⟩
  refine ⟨?_,?_⟩
  · ext i j
    let s : Finset I := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (hsub s).isHermitian.apply ⟨i,hi⟩ ⟨j,hj⟩
  · intro x
    have h := (hsub x.support).dotProduct_mulVec_nonneg (fun i : x.support => x i)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using h

theorem posSemidef_finite_quad {I : Type} {M : Matrix I I ℂ} (hM : M.PosSemidef)
    (s : Finset I) (z : I → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).re := by
  have h := (hM.submatrix (Subtype.val : s → I)).dotProduct_mulVec_nonneg (fun i : s => z i)
  rwa [finsetQuad_submatrix M s _ z (fun _ => rfl), RCLike.nonneg_iff, and_comm] at h

private theorem recoverChoiCorner_amplified_traceClass {A B C : Type} [Fintype A]
    (w : A → ℝ) (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J)
    (X : Matrix (A × C) (A × C) ℂ) (hX : IsTraceClass X) :
    IsTraceClass (tensorApply (recoverChoiCorner w J) X) := by
  classical
  have hform : tensorApply (recoverChoiCorner w J) X =
      ∑ u : A, ∑ v : A, ((w u : ℂ) * (w v : ℂ))⁻¹ •
        QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff
          (J.submatrix (fun i : B => (u,i)) (fun j : B => (v,j)))
          (X.submatrix (fun i : C => (u,i)) (fun j : C => (v,j))) := by
    ext i j
    simp only [tensorApply, recoverChoiCorner, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff, Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hform]
  apply traceClass_sum
  intro u _
  apply traceClass_sum
  intro v _
  apply traceClass_scalar
  exact traceClass_tensor ((traceClass_corner hJ (fun i : B => (u,i)) (fun j : B => (v,j))
    (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq)))
      (traceClass_corner hX (fun i : C => (u,i)) (fun j : C => (v,j))
        (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq))

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private theorem trace_diag_fin_ancilla {B C : Type} [Fintype C] {M : Matrix (B × C) (B × C) ℂ}
    (hM : IsTraceClass M) : (∑' p : B × C, M p p) = ∑ c : C, ∑' b : B, M (b,c) (b,c) := by
  let e := Equiv.prodComm C B
  rw [← e.tsum_eq (fun p => M p p)]
  have hT : Summable (fun p : C × B => M (p.2,p.1) (p.2,p.1)) :=
    e.summable_iff.mpr (diagonal_summable hM)
  change (∑' p : C × B, M (p.2,p.1) (p.2,p.1)) = _
  rw [hT.tsum_prod, tsum_fintype]

theorem recoverChoiCorner_channel {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Matrix (A × B) (A × B) ℂ)
    (hJ : IsTraceClass J) (hJp : J.PosSemidef)
    (htr : ∀ u v, ∑' j : B, J (u,j) (v,j) = if u = v then (w u : ℂ) * (w u : ℂ) else 0) :
    IsTraceClassChannel (recoverChoiCorner w J) := by
  refine ⟨fun X _ => recoverChoiCorner_traceClass w J hJ X, ?_,?_,?_⟩
  · intro X Y hx hy
    ext a b
    simp [recoverChoiCorner, mul_add, add_mul, Finset.sum_add_distrib]
  · intro c X hx
    ext a b
    simp only [recoverChoiCorner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    ring
  · intro n ρ
    let X := ρ.coefficients
    let M := tensorApply (recoverChoiCorner w J) X
    have hX : IsDensity X := ρ.density
    have hM := recoverChoiCorner_amplified_traceClass w J hJ X hX.1
    have hMp : M.PosSemidef := recoverChoiCorner_cp w J hJp X (finite_quad_posSemidef hX.2.1)
    change IsDensity M
    refine ⟨hM, posSemidef_finite_quad hMp, Complex.reCLM.summable (diagonal_summable hM),?_⟩
    have hT : ∑' p, M p p = ∑' p, X p p := by
      rw [trace_diag_fin_ancilla hM, trace_diag_fin_ancilla hX.1]
      apply Finset.sum_congr rfl
      intro k hk
      exact (recoverChoiCorner_preserves_trace w hw J hJ htr (fun i j => X (i,k) (j,k))).trans
        (tsum_fintype _).symm
    change (∑' p, Complex.reCLM (M p p)) = 1
    rw [← Complex.reCLM.map_tsum (diagonal_summable hM), hT,
      Complex.reCLM.map_tsum (diagonal_summable hX.1)]
    exact hX.2.2.2

end GaussRepeaterNoGo


namespace GaussRepeaterNoGo

private theorem traceClassChannel_map_sum {I J K : Type} (s : Finset K) (X : K → Matrix I I ℂ)
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (hX : ∀ k ∈ s, IsTraceClass (X k)) : T (∑ k ∈ s, X k) = ∑ k ∈ s, T (X k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using hT.2.2.1 (0 : ℂ) (0 : Matrix I I ℂ) traceClass_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hT.2.1 _ _ (hX a (Finset.mem_insert_self _ _))
        (traceClass_sum s X (fun k hk => hX k (Finset.mem_insert_of_mem hk))),
      ih (fun k hk => hX k (Finset.mem_insert_of_mem hk))]

/-- A positive, nonzero diagonal weight does not lose any coefficients of a channel on a finite input basis. -/
theorem recoverChoiCorner_eq_channel {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (T : Matrix A A ℂ → Matrix B B ℂ)
    (hT : IsTraceClassChannel T) (X : Matrix A A ℂ) :
    recoverChoiCorner w
      (fun a b => (w a.1 : ℂ) * (w b.1 : ℂ) * T (Matrix.single a.1 b.1 1) a.2 b.2) X = T X := by
  classical
  let U (u v : A) := Matrix.single u v (1 : ℂ)
  have hX : X = ∑ u : A, ∑ v : A, X u v • U u v := by
    ext i j
    have hs (u : A) : (∑ v, if i = u ∧ j = v then X u v else 0) = if i = u then X u j else 0 := by
      by_cases h : i = u <;> simp [h, Finset.sum_ite_eq]
    simp [U, Matrix.sum_apply, Matrix.single_apply, hs, Finset.sum_ite_eq, Eq.comm]
  have hS (u v : A) : IsTraceClass (X u v • U u v) := traceClass_scalar _ (traceClass_single _ _ _)
  have hX' : T X = ∑ u : A, ∑ v : A, X u v • T (U u v) := by
    conv_lhs => rw [hX]
    rw [traceClassChannel_map_sum _ _ hT (fun u _ => traceClass_sum _ _ (fun v _ => hS u v))]
    apply Finset.sum_congr rfl
    intro u _
    rw [traceClassChannel_map_sum _ _ hT (fun v _ => hS u v)]
    apply Finset.sum_congr rfl
    intro v _
    exact hT.2.2.1 _ _ (traceClass_single _ _ _)
  rw [hX']
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, recoverChoiCorner]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have hu : (w u : ℂ) ≠ 0 := by exact_mod_cast hw u
  have hv : (w v : ℂ) ≠ 0 := by exact_mod_cast hw v
  dsimp [U]
  have h := inv_mul_cancel₀ (mul_ne_zero hu hv)
  calc
    _ = (((w u : ℂ) * (w v : ℂ))⁻¹ * ((w u : ℂ) * (w v : ℂ))) *
        (X u v * T (Matrix.single u v 1) i j) := by ring
    _ = _ := by rw [h, one_mul]

end GaussRepeaterNoGo

open MeasureTheory
open Filter Set
open scoped Topology

namespace GaussRepeaterNoGo

/-- The Husimi characteristic formula gives continuity of the Weyl characteristic function. -/
theorem continuous_of_husimi_characteristic {J : Type} [Fintype J] (Q : (J → ℝ) → ℝ)
    (hQ : Integrable Q) (χ : (J → ℝ) → ℂ)
    (hχ : ∀ t, (∫ β : J → ℝ, Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) * (Q β : ℂ)) =
      (Real.exp (-(∑ j, t j ^ 2) / 4) : ℂ) * χ t) : Continuous χ := by
  let F (t β : J → ℝ) := Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) * (Q β : ℂ)
  have hc : Continuous fun t => ∫ β, F t β := by
    refine continuous_of_dominated (bound := fun β => ‖Q β‖) (fun t => ?_) (fun t => ?_) hQ.norm ?_
    · have ht : Continuous fun β : J → ℝ => Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) := by fun_prop
      exact ht.aestronglyMeasurable.mul (Complex.ofRealCLM.integrable_comp hQ).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun β => by
        dsimp [F]
        simp [norm_mul, Complex.norm_exp, Complex.mul_re])
    · exact Filter.Eventually.of_forall (fun β => by unfold F; fun_prop)
  let g (t : J → ℝ) : ℂ := Real.exp (-(∑ j, t j ^ 2) / 4)
  have hg : Continuous g := by unfold g; fun_prop
  have hgn (t : J → ℝ) : g t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have H : χ = fun t => (∫ β, F t β) / g t := by
    funext t
    rw [show (∫ β, F t β) = g t * χ t from hχ t, mul_comm, mul_div_cancel_right₀ (χ t) (hgn t)]
  rw [H]
  exact hc.div hg hgn

/-- Pointwise almost-everywhere equality upgrades to simultaneous equality when both profiles are continuous almost everywhere. -/
theorem ae_continuous_profiles_eq {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype J] {f g : Ω → (J → ℝ) → ℂ}
    (hf : ∀ᵐ x ∂μ, Continuous (f x)) (hg : ∀ᵐ x ∂μ, Continuous (g x))
    (h : ∀ t, ∀ᵐ x ∂μ, f x t = g x t) : ∀ᵐ x ∂μ, ∀ t, f x t = g x t := by
  classical
  let q : (J → ℚ) → (J → ℝ) := fun x j => x j
  have hd : DenseRange q := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hq : ∀ᵐ x ∂μ, ∀ t : J → ℚ, f x (q t) = g x (q t) :=
    ae_all_iff.mpr (fun t => h (q t))
  filter_upwards [hf,hg,hq] with x hfx hgx hqx
  exact congrFun (hd.equalizer hfx hgx (funext hqx))

end GaussRepeaterNoGo

open MeasureTheory
open scoped ENNReal

namespace GaussRepeaterNoGo

private noncomputable def homPhase (t x : ℝ) : ℂ := Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)

private theorem phase_cont (t : ℝ) : Continuous (homPhase t) := by unfold homPhase; fun_prop

private theorem phase_norm (t x : ℝ) : ‖homPhase t x‖ = 1 := by
  simp [homPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem phase_integrable (t : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun x => homPhase t x * f x) :=
  hf.bdd_mul (phase_cont t).aestronglyMeasurable (Filter.Eventually.of_forall (fun x => le_of_eq (phase_norm t x)))

private theorem positive_parts (x : ℝ) : max x 0 - max (-x) 0 = x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · have hx' := (not_le.mp hx).le
    rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), zero_sub, neg_neg]

/-- A real integrable signed density is determined by the characteristic function of its signed measure. -/
private theorem real_transform_zero {f : ℝ → ℝ} (hf : Integrable f)
    (hchar : ∀ t, (∫ x, homPhase t x * (f x : ℂ)) = 0) : f =ᵐ[volume] 0 := by
  let p (x : ℝ) := ENNReal.ofReal (f x)
  let q (x : ℝ) := ENNReal.ofReal (-f x)
  let μ := volume.withDensity p
  let ν := volume.withDensity q
  have hp : AEMeasurable p volume := hf.aemeasurable.ennreal_ofReal
  have hq : AEMeasurable q volume := hf.neg.aemeasurable.ennreal_ofReal
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.withDensity p) Set.univ < ⊤
    rw [withDensity_apply p MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
      hf.hasFiniteIntegral⟩
  letI : IsFiniteMeasure ν := ⟨by
    change (volume.withDensity q) Set.univ < ⊤
    rw [withDensity_apply q MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _))
      hf.hasFiniteIntegral⟩
  have hμν : μ = ν := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply_real, charFun_apply_real]
    change (∫ x, homPhase t x ∂volume.withDensity p) = ∫ x, homPhase t x ∂volume.withDensity q
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hq (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [p, q, Complex.real_smul]
    change (∫ x, ((max (f x) 0 : ℝ) : ℂ) * homPhase t x) =
      (∫ x, ((max (-f x) 0 : ℝ) : ℂ) * homPhase t x)
    have hp' : Integrable (fun x => ((max (f x) 0 : ℝ) : ℂ) * homPhase t x) := by
      have H := phase_integrable t (Complex.ofRealCLM.integrable_comp (hf.sup (integrable_zero ℝ ℝ volume)))
      exact H.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    have hq' : Integrable (fun x => ((max (-f x) 0 : ℝ) : ℂ) * homPhase t x) := by
      have H := phase_integrable t (Complex.ofRealCLM.integrable_comp (hf.neg.sup (integrable_zero ℝ ℝ volume)))
      exact H.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    apply sub_eq_zero.mp
    rw [← integral_sub hp' hq']
    calc
      _ = ∫ x, homPhase t x * (f x : ℂ) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [← sub_mul, ← Complex.ofReal_sub, positive_parts]
        exact mul_comm _ _
      _ = 0 := hchar t
  have he : p =ᵐ[volume] q := (withDensity_eq_iff_of_sigmaFinite hp hq).mp hμν
  filter_upwards [he] with x hx
  have hr := congrArg ENNReal.toReal hx
  change max (f x) 0 = max (-f x) 0 at hr
  change f x = 0
  rw [← positive_parts (f x), hr, sub_self]

private theorem phase_conj (t x : ℝ) : star (homPhase t x) = homPhase (-t) x := by
  rw [homPhase, homPhase, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

private theorem transform_conj_zero {F : ℝ → ℂ} (hF : Integrable F)
    (h : ∀ t, (∫ x, homPhase t x * F x) = 0) (t : ℝ) :
    (∫ x, homPhase t x * star (F x)) = 0 := by
  have hEq : (∫ x, homPhase t x * star (F x)) = Complex.conjCLE (∫ x, homPhase (-t) x * F x) := by
    rw [← Complex.conjCLE.integral_comp_comm]
    apply integral_congr_ae
    filter_upwards [] with x
    change homPhase t x * star (F x) = star (homPhase (-t) x * F x)
    rw [star_mul, phase_conj, neg_neg, mul_comm]
  rw [hEq,h,map_zero]

/-- Equality of the real-frequency Fourier integrals of two L¹ complex functions implies almost-everywhere equality. -/
theorem homodyne_fourier_ae_unique (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g)
    (he : ∀ t : ℝ, (∫ x, homPhase t x * f x) = ∫ x, homPhase t x * g x) :
    f =ᵐ[volume] g := by
  let F (x : ℝ) := f x - g x
  have hF : Integrable F := hf.sub hg
  have h (t : ℝ) : (∫ x, homPhase t x * F x) = 0 := by
    simp only [F, mul_sub, integral_sub (phase_integrable t hf) (phase_integrable t hg), he t, sub_self]
  have hc (t : ℝ) := transform_conj_zero hF h t
  have hconj : Integrable (fun x => star (F x)) := Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  have hre (t : ℝ) : (∫ x, homPhase t x * ((F x).re : ℂ)) = 0 := by
    have hz : (∫ x, homPhase t x * (F x + star (F x))) = 0 := by
      simp only [mul_add, integral_add (phase_integrable t hF) (phase_integrable t hconj), h t, hc t, add_zero]
    have heq (x : ℝ) : F x + star (F x) = 2 * ((F x).re : ℂ) := by
      apply Complex.ext <;> simp [Complex.star_def] <;> ring
    simp_rw [heq, ← mul_left_comm (2 : ℂ), integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have him (t : ℝ) : (∫ x, homPhase t x * ((F x).im : ℂ)) = 0 := by
    have hz : (∫ x, homPhase t x * (F x - star (F x))) = 0 := by
      simp only [mul_sub, integral_sub (phase_integrable t hF) (phase_integrable t hconj), h t, hc t, sub_self]
    have heq (x : ℝ) : F x - star (F x) = (2 * Complex.I) * ((F x).im : ℂ) := by
      apply Complex.ext <;> simp [Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring
    simp_rw [heq, ← mul_left_comm (2 * Complex.I), integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hr := real_transform_zero (Complex.reCLM.integrable_comp hF) hre
  have hi := real_transform_zero (Complex.imCLM.integrable_comp hF) him
  filter_upwards [hr,hi] with x hrx hix
  apply sub_eq_zero.mp
  exact Complex.ext hrx hix

end GaussRepeaterNoGo

open MeasureTheory Matrix

namespace GaussRepeaterNoGo

/-- The scalar inversion kernel that arises when a joint Gaussian characteristic function is conditioned on a homodyne record. -/
theorem gaussian_homodyne_fourier_identity (a : ℝ) (ha : 0 < a) (b c : ℂ) (u : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * u * x) *
      Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c)) =
    ((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ) *
      Complex.exp (-(a : ℂ) * u ^ 2 + b * u + c) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let A : ℂ := -(1 / (4 * (a : ℂ)))
  let B : ℂ := Complex.I * u - Complex.I * b / (2 * (a : ℂ))
  let C : ℂ := b ^ 2 / (4 * (a : ℂ)) + c
  have hA : A.re < 0 := by
    dsimp [A]
    have ht : 0 < 1 / (4 * a) := by positivity
    exact_mod_cast (neg_lt_zero.mpr ht : -(1 / (4 * a)) < 0)
  have he (x : ℝ) : Complex.exp (Complex.I * u * x) *
      Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c) =
        Complex.exp (A * x ^ 2 + B * x + C) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [A,B,C]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic hA B C]
  dsimp [A,B,C]
  rw [neg_neg]
  congr 1
  congr 1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The quadratic form in a Gaussian channel's characteristic-function action transforms by covariance congruence. -/
theorem gaussian_channel_quadratic {I O : Type} [Fintype I] [Fintype O]
    (X : Matrix O I ℝ) (V : Matrix I I ℝ) (Y : Matrix O O ℝ) (u : O → ℝ) :
    (X.transpose *ᵥ u) ⬝ᵥ (V *ᵥ (X.transpose *ᵥ u)) + u ⬝ᵥ (Y *ᵥ u) =
      u ⬝ᵥ ((X * V * X.transpose + Y) *ᵥ u) := by
  rw [Matrix.add_mulVec, dotProduct_add]
  congr 1
  calc
    _ = (u ᵥ* X) ⬝ᵥ (V *ᵥ (X.transpose *ᵥ u)) := by
      rw [Matrix.mulVec_transpose X u]
    _ = u ⬝ᵥ (X *ᵥ (V *ᵥ (X.transpose *ᵥ u))) := (Matrix.dotProduct_mulVec u X _).symm
    _ = _ := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end GaussRepeaterNoGo


open MeasureTheory

namespace GaussRepeaterNoGo

/-- The Gaussian form of a homodyne outcome density follows almost everywhere from its joint characteristic function. -/
theorem gaussian_homodyne_ae_profile (a : ℝ) (ha : 0 < a) (b c : ℂ)
    (f : ℝ → ℂ) (hf : Integrable f)
    (hchar : ∀ u : ℝ, (∫ x : ℝ, Complex.exp (Complex.I * u * x) * f x) =
      Complex.exp (-(a : ℂ) * u ^ 2 + b * u + c)) :
    f =ᵐ[volume] fun x => (((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let N := ((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ)
  have hn : N ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
    (by exact_mod_cast Real.pi_ne_zero) (one_div_ne_zero (mul_ne_zero (by norm_num) ha'))))
  let F (x : ℝ) := N⁻¹ * Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c)
  change f =ᵐ[volume] F
  have hF : Integrable F := by
    let A : ℂ := -(1 / (4 * (a : ℂ)))
    let B : ℂ := -Complex.I * b / (2 * (a : ℂ))
    let C : ℂ := b ^ 2 / (4 * (a : ℂ)) + c
    have hA : A.re < 0 := by
      dsimp [A]
      have ht : 0 < 1 / (4 * a) := by positivity
      exact_mod_cast (neg_lt_zero.mpr ht : -(1 / (4 * a)) < 0)
    refine ((integrable_cexp_quadratic' hA B C).const_mul N⁻¹).congr ?_
    filter_upwards [] with x
    dsimp [F]
    congr 2
    dsimp [A,B,C]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  apply homodyne_fourier_ae_unique f F hf hF
  intro t
  have hφ (x : ℝ) : homPhase t x = Complex.exp (Complex.I * t * x) := by
    unfold homPhase
    congr 1
    ring
  simp_rw [hφ, hchar]
  trans N⁻¹ * (N * Complex.exp (-(a : ℂ) * t ^ 2 + b * t + c))
  · rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · simp only [F]
    simp_rw [mul_left_comm (Complex.exp (Complex.I * t * (_ : ℝ))) N⁻¹]
    rw [integral_const_mul]
    rw [gaussian_homodyne_fourier_identity a ha b c t]

/-- Dividing the joint Gaussian density by the record marginal leaves the Schur-complement variance and the conditional mean. -/
theorem homodyne_schur_exponent (v α q m z x : ℝ) (hv : v ≠ 0) :
    (((-(α : ℂ) / 2 + Complex.I * (z : ℂ) - Complex.I * (x : ℂ)) ^ 2) / (v : ℂ) -
      (q : ℂ) / 4 + Complex.I * (m : ℂ)) =
    ((Complex.I * (z : ℂ) - Complex.I * (x : ℂ)) ^ 2) / (v : ℂ) -
      ((q : ℂ) - (α : ℂ)^2 / (v : ℂ)) / 4 +
      Complex.I * ((m : ℂ) + (α : ℂ) * ((x : ℂ) - (z : ℂ)) / (v : ℂ)) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  field_simp
  ring

end GaussRepeaterNoGo


open MeasureTheory

namespace GaussRepeaterNoGo

/-- The same conditional characteristic-function profile with the published one-coordinate record type. -/
theorem gaussian_homodyne_fin_one_profile (a : ℝ) (ha : 0 < a) (b c : ℂ)
    (f : (Fin 1 → ℝ) → ℂ) (hf : Integrable f)
    (hchar : ∀ u : ℝ, (∫ x : Fin 1 → ℝ, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * f x) =
      Complex.exp (-(a : ℂ) * u ^ 2 + b * u + c)) :
    f =ᵐ[volume] fun x => (((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp (((b - Complex.I * x 0) ^ 2) / (4 * (a : ℂ)) + c) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hes := he.symm e
  let g (x : ℝ) := f (e.symm x)
  have hg : Integrable g := hes.integrable_comp_of_integrable hf
  have hgchar (t : ℝ) : (∫ x : ℝ, Complex.exp (Complex.I * t * x) * g x) =
      Complex.exp (-(a : ℂ) * t ^ 2 + b * t + c) := by
    have h := hes.integral_comp' (fun y : Fin 1 → ℝ => Complex.exp (Complex.I * ((t * y 0 : ℝ) : ℂ)) * f y)
    simpa [g, e, Complex.ofReal_mul, mul_assoc] using h.trans (hchar t)
  have hr := gaussian_homodyne_ae_profile a ha b c g hg hgchar
  filter_upwards [he.quasiMeasurePreserving.ae_eq_comp hr] with x hx
  simp only [Function.comp_def, g, MeasurableEquiv.symm_apply_apply] at hx
  exact hx

end GaussRepeaterNoGo

open Matrix

namespace GaussRepeaterNoGo



/-- Only the two quadratures of the detected mode are removed from a probe. -/
def eraseHomodyne {I : Type} [DecidableEq I] (j : I) (ξ : (I × Fin 2) → ℝ) : (I × Fin 2) → ℝ :=
  fun a => if a.1 = j then 0 else ξ a

private theorem replace_mode_eq {I : Type} [DecidableEq I] (j : I) (u : ℝ) (ξ : (I × Fin 2) → ℝ) :
    (fun a : (I × Fin 2) => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a) =
      eraseHomodyne j ξ + u • Pi.single (j,0) 1 := by
  funext ⟨a,k⟩
  by_cases ha : a = j
  · subst a
    fin_cases k <;> simp [eraseHomodyne]
  · simp [eraseHomodyne, ha, Prod.ext_iff]

private theorem dotProduct_col_row {S : Type} [Fintype S] (V : Matrix S S ℝ) (hV : V.transpose = V)
    (k : S) (ξ : S → ℝ) : ξ ⬝ᵥ V.col k = (V *ᵥ ξ) k := by
  simp only [dotProduct, Matrix.col, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hV,mul_comm]

private theorem homodyne_probe_quad {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix ((I × Fin 2)) ((I × Fin 2)) ℝ) (hV : V.transpose = V) (j : I) (u : ℝ) (ξ : (I × Fin 2) → ℝ) :
    let ξu : (I × Fin 2) → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
    let w := eraseHomodyne j ξ
    ξu ⬝ᵥ (V *ᵥ ξu) = w ⬝ᵥ (V *ᵥ w) + 2 * u * (V *ᵥ w) (j,0) + u^2 * V (j,0) (j,0) := by
  dsimp only
  rw [replace_mode_eq]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, add_dotProduct,
    dotProduct_add, dotProduct_smul, smul_dotProduct, single_dotProduct, smul_eq_mul]
  rw [dotProduct_col_row V hV]
  simp only [Matrix.col, hV]
  ring

private theorem homodyne_probe_mean {I : Type} [Fintype I] [DecidableEq I]
    (d : (I × Fin 2) → ℝ) (j : I) (u : ℝ) (ξ : (I × Fin 2) → ℝ) :
    let ξu : (I × Fin 2) → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
    d ⬝ᵥ ξu = d ⬝ᵥ eraseHomodyne j ξ + u * d (j,0) := by
  dsimp only
  rw [replace_mode_eq, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]

/-- The Gaussian characteristic exponent for the homodyne probe separates into a scalar Fourier Gaussian and the retained-mode terms. -/
theorem homodyne_joint_gaussian_exponent {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix ((I × Fin 2)) ((I × Fin 2)) ℝ) (hV : V.transpose = V) (d : (I × Fin 2) → ℝ)
    (j : I) (u : ℝ) (ξ : (I × Fin 2) → ℝ) :
    let ξu : (I × Fin 2) → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
    let w := eraseHomodyne j ξ
    (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) +
      -(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ) =
    -((V (j,0) (j,0) : ℂ) / 4) * u^2 + (-((V *ᵥ w) (j,0) : ℂ) / 2 + Complex.I * (d (j,0) : ℂ)) * u +
      (-(1/4 : ℂ) * (((w ⬝ᵥ (V *ᵥ w)) + (ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ) +
        Complex.I * ((d ⬝ᵥ w : ℝ) : ℂ)) := by
  dsimp only
  rw [homodyne_probe_quad V hV j u ξ, homodyne_probe_mean d j u ξ]
  push_cast
  ring

end GaussRepeaterNoGo

open MeasureTheory Matrix

namespace GaussRepeaterNoGo



/-- The marginal density of a homodyne outcome at mean `z` and covariance entry `v`. -/
noncomputable def homodyneWeight (v z x : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * v))⁻¹ * Real.exp (-(x - z)^2 / v)

lemma homodyneWeight_pos {v : ℝ} (hv : 0 < v) (z x : ℝ) : 0 < homodyneWeight v z x := by
  unfold homodyneWeight
  positivity

/-- The characteristic exponent after homodyne conditioning and resetting the measured mode to vacuum. -/
noncomputable def homodyneExponent {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix ((I × Fin 2)) ((I × Fin 2)) ℝ) (d : (I × Fin 2) → ℝ) (j : I) (x : ℝ) (ξ : (I × Fin 2) → ℝ) : ℂ :=
  let k : (I × Fin 2) := (j,0)
  let w := eraseHomodyne j ξ
  let α := (V *ᵥ w) k
  let v := V k k
  (-( ((w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2 - α^2 / v) : ℝ) : ℂ) / 4 +
    Complex.I * (((d ⬝ᵥ w + α * (x - d k) / v) : ℝ) : ℂ))

private theorem homodyneNormalizer (v : ℝ) (hv : 0 < v) :
    ((Real.pi : ℂ) / (1 / (4 * ((v / 4 : ℝ) : ℂ)))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi * v) : ℂ) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have h : (Real.pi : ℂ) / (1 / (4 * ((v / 4 : ℝ) : ℂ))) = ((Real.pi * v : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [h, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private theorem homodyneMarginalExponent (v z x : ℝ) :
    (Complex.I * (z : ℂ) - Complex.I * (x : ℂ))^2 / (v : ℂ) = ((-(x - z)^2 / v : ℝ) : ℂ) := by
  push_cast
  congr 1
  rw [← mul_sub, mul_pow, Complex.I_sq]
  ring

/-- Fourier inversion determines the record density at each fixed characteristic probe. -/
theorem homodyne_joint_to_conditional_fixed {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix ((I × Fin 2)) ((I × Fin 2)) ℝ) (hV : V.transpose = V) (d : (I × Fin 2) → ℝ)
    (j : I) (hv : 0 < V (j,0) (j,0))
    (F : (Fin 1 → ℝ) → ((I × Fin 2) → ℝ) → ℂ)
    (ξ : (I × Fin 2) → ℝ) (hF : Integrable (fun x => F x ξ))
    (h : ∀ u : ℝ,
      let ξu : (I × Fin 2) → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
      (∫ x, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * F x ξ) =
        Complex.exp (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) *
        Complex.exp (-(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ)))
    : ∀ᵐ x, F x ξ = (homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0) : ℂ) *
      Complex.exp (homodyneExponent V d j (x 0) ξ) := by
  let k : (I × Fin 2) := (j,0)
  let v := V k k
  let w := eraseHomodyne j ξ
  let α := (V *ᵥ w) k
  let q := w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2
  let m := d ⬝ᵥ w
  let b : ℂ := -(α : ℂ) / 2 + Complex.I * (d k : ℂ)
  let c : ℂ := -(1/4 : ℂ) * (q : ℂ) + Complex.I * (m : ℂ)
  have h' : ∀ u : ℝ, (∫ x : Fin 1 → ℝ, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * F x ξ) =
      Complex.exp (-((v / 4 : ℝ) : ℂ) * u^2 + b*u+c) := by
    intro u
    rw [h u, ← Complex.exp_add, homodyne_joint_gaussian_exponent V hV d j u ξ]
    dsimp only [b,c,k,v,α,q,m,w]
    push_cast
    ring_nf
  have he := gaussian_homodyne_fin_one_profile (v / 4) (div_pos hv (by norm_num)) b c (fun x => F x ξ) hF h'
  filter_upwards [he] with x hx
  rw [hx, homodyneNormalizer v hv]
  have hden : 4 * ((v / 4 : ℝ) : ℂ) = (v : ℂ) := by push_cast; ring
  rw [hden]
  have harg : ((b - Complex.I * (x 0 : ℂ))^2) / (v : ℂ) + c =
      ((-(x 0 - d k)^2 / v : ℝ) : ℂ) + homodyneExponent V d j (x 0) ξ := by
    calc
      _ = ((-(α : ℂ)/2 + Complex.I * (d k : ℂ) - Complex.I * (x 0 : ℂ))^2) / (v : ℂ) -
        (q : ℂ)/4 + Complex.I * (m : ℂ) := by unfold b c; ring
      _ = _ := by
        rw [homodyne_schur_exponent v α q m (d k) (x 0) hv.ne',homodyneMarginalExponent]
        simp only [homodyneExponent, k, v, w, α, q, m]
        push_cast
        ring
  rw [harg,Complex.exp_add,← mul_assoc]
  simp [homodyneWeight, k, v, Complex.ofReal_mul]

/-- The homodyne input-output Fourier law determines a simultaneous conditional characteristic profile. -/
theorem homodyne_joint_to_conditional {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix ((I × Fin 2)) ((I × Fin 2)) ℝ) (hV : V.transpose = V) (d : (I × Fin 2) → ℝ)
    (j : I) (hv : 0 < V (j,0) (j,0))
    (F : (Fin 1 → ℝ) → ((I × Fin 2) → ℝ) → ℂ)
    (hF : ∀ ξ, Integrable (fun x => F x ξ))
    (h : ∀ (ξ : (I × Fin 2) → ℝ) (u : ℝ),
      let ξu : (I × Fin 2) → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
      (∫ x, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * F x ξ) =
        Complex.exp (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) *
        Complex.exp (-(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ)))
    (hc : ∀ᵐ x, Continuous (F x)) :
    ∀ᵐ x, ∀ ξ, F x ξ = (homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0) : ℂ) *
      Complex.exp (homodyneExponent V d j (x 0) ξ) := by
  apply ae_continuous_profiles_eq hc
  · exact Filter.Eventually.of_forall fun x => by
      unfold homodyneExponent
      have hw : Continuous (eraseHomodyne j : ((I × Fin 2) → ℝ) → ((I × Fin 2) → ℝ)) := by
        exact continuous_pi fun a => by by_cases H : a.1 = j <;> simp [eraseHomodyne,H] <;> fun_prop
      dsimp only
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
  · exact fun ξ => homodyne_joint_to_conditional_fixed V hV d j hv F ξ (hF ξ) (h ξ)

end GaussRepeaterNoGo

open MeasureTheory Matrix Filter
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo

private def homodyneQuadratures {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun a => ξ (a,0)) (fun a => ξ (a,1))

private def homodyneProbe {n : ℕ} (t : Fin n ⊕ Fin n → ℝ) : Fin n × Fin 2 → ℝ :=
  fun a => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)

private theorem stateCharacteristicContinuous {n : ℕ} {ρ : OscillatorKernel (Fin n)}
    (Q : (Fin n ⊕ Fin n → ℝ) → ℝ) (hQ : Integrable Q)
    (hχ : ∀ t, (∫ β : Fin n ⊕ Fin n → ℝ, Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) * (Q β : ℂ)) =
      (Real.exp (-(∑ j, t j ^ 2) / 4) : ℂ) * oscillatorCharacteristic ρ (homodyneProbe t)) :
    Continuous (oscillatorCharacteristic ρ) := by
  have h := continuous_of_husimi_characteristic Q hQ (oscillatorCharacteristic ρ ∘ homodyneProbe) hχ
  have hq : Continuous (homodyneQuadratures (n := n)) := by
    exact continuous_pi fun a => by cases a <;> simp [homodyneQuadratures] <;> fun_prop
  convert h.comp hq using 1
  funext ξ
  congr 1
  funext ⟨a,k⟩
  fin_cases k <;> simp [homodyneProbe, homodyneQuadratures]

private theorem characteristic_continuity_relabel {I : Type} [Fintype I]
    (ρ : State (Occupation I))
    (hFin : ∀ (n : ℕ) (σ : State (Occupation (Fin n))), Continuous (oscillatorCharacteristic σ.coefficients)) :
    Continuous (oscillatorCharacteristic ρ.coefficients) := by
  classical
  let e := (Fintype.equivFin I).symm
  let q : Occupation (Fin (Fintype.card I)) ≃ Occupation I := Equiv.arrowCongr e (Equiv.refl ℕ)
  let σ : OscillatorKernel (Fin (Fintype.card I)) := ρ.coefficients.submatrix q q
  have hd : IsDensity σ := by
    refine ⟨traceClass_corner ρ.density.1 q q q.injective q.injective,
      posSemidef_finite_quad ((finite_quad_posSemidef ρ.density.2.1).submatrix q), ?_, ?_⟩
    · exact q.summable_iff.mpr ρ.density.2.2.1
    · exact (q.tsum_eq (fun i => (ρ.coefficients i i).re)).trans ρ.density.2.2.2
  let φ (ξ : I × Fin 2 → ℝ) (a : Fin (Fintype.card I) × Fin 2) := ξ (e a.1,a.2)
  have hφ : Continuous φ := continuous_pi (fun a => continuous_apply (e a.1,a.2))
  have he (ξ : I × Fin 2 → ℝ) (u v : Occupation (Fin (Fintype.card I))) :
      oscillatorWeylKernel (φ ξ) u v = oscillatorWeylKernel ξ (q u) (q v) := by
    unfold oscillatorWeylKernel
    rw [← e.prod_comp]
    apply Finset.prod_congr rfl
    intro j _
    have hq (w : Occupation (Fin (Fintype.card I))) : q w (e j) = w j := by
      change w (e.symm (e j)) = w j
      rw [e.symm_apply_apply]
    simp only [φ,hq]
  have hχ : oscillatorCharacteristic ρ.coefficients = oscillatorCharacteristic σ ∘ φ := by
    funext ξ
    change oscillatorCharacteristic ρ.coefficients ξ = oscillatorCharacteristic σ (φ ξ)
    unfold oscillatorCharacteristic
    simp only [σ, Matrix.submatrix_apply, he]
    calc
      _ = ∑' u : Occupation (Fin (Fintype.card I)), ∑' v : Occupation I,
          ρ.coefficients (q u) v * oscillatorWeylKernel ξ v (q u) := (q.tsum_eq _).symm
      _ = _ := by
        apply tsum_congr
        intro u
        exact (q.tsum_eq (fun v => ρ.coefficients (q u) v * oscillatorWeylKernel ξ v (q u))).symm
  rw [hχ]
  exact (hFin _ ⟨σ,hd⟩).comp hφ

private theorem characteristic_zero {I : Type} [Fintype I] (M : OscillatorKernel I)
    (hZ : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0) :
    oscillatorCharacteristic M 0 = ∑' u, M u u := by
  classical
  have hW (u v : Occupation I) : oscillatorWeylKernel 0 v u = (if v = u then 1 else 0) := by
    simp only [oscillatorWeylKernel, Pi.zero_apply, Complex.ofReal_zero, neg_zero, mul_zero, add_zero, zero_div, hZ]
    by_cases huv : v = u
    · subst v
      simp
    · obtain ⟨i,hi⟩ : ∃ i, v i ≠ u i := by simpa [funext_iff] using huv
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).trans (if_neg huv).symm
  unfold oscillatorCharacteristic
  apply tsum_congr
  intro u
  simp_rw [hW]
  rw [tsum_eq_single u]
  · simp
  · intro v hv
    simp [hv]

private theorem characteristic_smul {I : Type} [Fintype I] (M : OscillatorKernel I) (c : ℂ)
    (ξ : I × Fin 2 → ℝ) : oscillatorCharacteristic (c • M) ξ = c * oscillatorCharacteristic M ξ := by
  unfold oscillatorCharacteristic
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

private def oneAncillaEquiv (I : Type) : I × Fin 1 ≃ I where
  toFun := Prod.fst
  invFun := fun i => (i,0)
  left_inv := fun ⟨_i,j⟩ => Prod.ext rfl (Subsingleton.elim 0 j)
  right_inv := fun _ => rfl

private theorem instrument_ae_positive {Ω I J : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} {M : Matrix I I ℂ} (hT : IsInstrument T) (hM : IsDensity M) :
    ∀ᵐ x, IsPosOp (T x M) := by
  let e := oneAncillaEquiv I
  let f := oneAncillaEquiv J
  let U := M.submatrix e e
  have hU : IsTraceClass U := traceClass_corner hM.1 e e e.injective e.injective
  have hp : IsPosOp U := posSemidef_finite_quad ((finite_quad_posSemidef hM.2.1).submatrix e)
  filter_upwards [hT.completelyPositive 1 U hU hp] with x hx
  exact posSemidef_finite_quad ((finite_quad_posSemidef hx).submatrix f.symm)

private theorem scaled_density {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) (hp : IsPosOp M)
    {p : ℝ} (hp' : 0 < p) (htrace : (∑' i, M i i) = (p : ℂ)) : IsDensity ((p⁻¹ : ℝ) • M) := by
  have hc : ((p⁻¹ : ℝ) • M) = ((p⁻¹ : ℝ) : ℂ) • M := by ext; rfl
  have hs := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hM
  rw [← hc] at hs
  have hsum : Summable (fun i => (((p⁻¹ : ℝ) • M) i i).re) :=
    Complex.reCLM.summable (diagonal_summable hs)
  refine ⟨hs,?_,hsum,?_⟩
  · intro s z
    have h : (∑ i ∈ s, ∑ j ∈ s, star (z i) * ((p⁻¹ : ℝ) • M) i j * z j) =
        ((p⁻¹ : ℝ) : ℂ) * (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j) := by
      simp only [Matrix.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change star (z i) * (((p⁻¹ : ℝ) : ℂ) * M i j) * z j = _
      ring
    rw [h, Complex.im_ofReal_mul, Complex.re_ofReal_mul, (hp s z).1, mul_zero]
    exact ⟨rfl, mul_nonneg (inv_nonneg.mpr hp'.le) (hp s z).2⟩
  · change (∑' i, Complex.reCLM (((p⁻¹ : ℝ) • M) i i)) = 1
    rw [← Complex.reCLM.map_tsum (diagonal_summable hs), hc]
    simp [Matrix.smul_apply, smul_eq_mul, tsum_mul_left, htrace, inv_mul_cancel₀ hp'.ne']

/-- Normalizing a homodyne outcome gives a density with its conditional Gaussian characteristic function. -/
theorem homodyne_reset_gaussian_core {I : Type} [Fintype I] [DecidableEq I] (j : I)
    (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I) (hH : IsHomodyneReset j H)
    (ρ : State (Occupation I)) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (hV : V.transpose = V)
    (d : I × Fin 2 → ℝ) (hv : 0 < V (j,0) (j,0))
    (hρ : ∀ ξ, oscillatorCharacteristic ρ.coefficients ξ =
      Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)))
    (hContinuous : ∀ σ : State (Occupation I), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0) :
    ∀ᵐ x : Fin 1 → ℝ,
      let p := homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0)
      IsDensity (p⁻¹ • H x ρ.coefficients) ∧
      ∀ ξ, oscillatorCharacteristic (p⁻¹ • H x ρ.coefficients) ξ =
        Complex.exp (homodyneExponent V d j (x 0) ξ) := by
  let F (x : Fin 1 → ℝ) := oscillatorCharacteristic (H x ρ.coefficients)
  let p (x : Fin 1 → ℝ) := homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0)
  have hp (x : Fin 1 → ℝ) : 0 < p x := homodyneWeight_pos hv _ _
  have hF (ξ : I × Fin 2 → ℝ) : Integrable (fun x => F x ξ) := by
    simpa [F] using (hH.2 ρ.coefficients ρ.density.1 ξ 0).1
  have hjoint (ξ : I × Fin 2 → ℝ) (u : ℝ) :
      let ξu := setModeX j u ξ
      (∫ x : Fin 1 → ℝ, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * F x ξ) =
        Complex.exp (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) *
        Complex.exp (-(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ)) := by
    simpa only [F, hρ] using (hH.2 ρ.coefficients ρ.density.1 ξ u).2
  have hz := homodyne_joint_to_conditional_fixed V hV d j hv F 0 (hF 0) (hjoint 0)
  have htrace : ∀ᵐ x, (∑' i, H x ρ.coefficients i i) = (p x : ℂ) := by
    filter_upwards [hz] with x hx
    rw [← characteristic_zero _ hZero]
    change F x 0 = (p x : ℂ)
    have he0 : homodyneExponent V d j (x 0) 0 = 0 := by
      unfold homodyneExponent
      have hw : eraseHomodyne j (0 : I × Fin 2 → ℝ) = 0 := by ext; simp [eraseHomodyne]
      simp [hw]
    simpa [p, he0] using hx
  have hD : ∀ᵐ x, IsDensity ((p x)⁻¹ • H x ρ.coefficients) := by
    filter_upwards [hH.1.traceClass ρ.coefficients ρ.density.1, instrument_ae_positive hH.1 ρ.density, htrace] with x ht hpos htr
    exact scaled_density ht hpos (hp x) htr
  have hc : ∀ᵐ x, Continuous (F x) := by
    filter_upwards [hD] with x hx
    have hn (ξ : I × Fin 2 → ℝ) : F x ξ = (p x : ℂ) *
        oscillatorCharacteristic ((p x)⁻¹ • H x ρ.coefficients) ξ := by
      rw [show ((p x)⁻¹ • H x ρ.coefficients) = (((p x)⁻¹ : ℝ) : ℂ) • H x ρ.coefficients by ext; rfl,
        characteristic_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hp x).ne', Complex.ofReal_one, one_mul]
    rw [show F x = _ from funext hn]
    exact continuous_const.mul (hContinuous ⟨_,hx⟩)
  have hcond := homodyne_joint_to_conditional V hV d j hv F hF hjoint hc
  filter_upwards [hD,hcond] with x hx he
  refine ⟨hx,fun ξ => ?_⟩
  rw [show ((p x)⁻¹ • H x ρ.coefficients) = (((p x)⁻¹ : ℝ) : ℂ) • H x ρ.coefficients by ext; rfl, characteristic_smul]
  change _ * F x ξ = _
  rw [he, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hp x).ne', Complex.ofReal_one, one_mul]

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

theorem _root_.solution {I : Type} [Fintype I] [DecidableEq I] (j : I)
    (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I) (hH : IsHomodyneReset j H)
    (ρ : State (Occupation I)) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (hV : V.transpose = V)
    (d : I × Fin 2 → ℝ) (hv : 0 < V (j,0) (j,0))
    (hρ : ∀ ξ, oscillatorCharacteristic ρ.coefficients ξ =
      Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))) :
    ∀ᵐ x : Fin 1 → ℝ,
      let k : I × Fin 2 := (j,0)
      let v := V k k
      let p := (Real.sqrt (Real.pi * v))⁻¹ * Real.exp (-(x 0 - d k)^2 / v)
      IsDensity (p⁻¹ • H x ρ.coefficients) ∧
      ∀ ξ : I × Fin 2 → ℝ,
        let w := fun a : I × Fin 2 => if a.1 = j then 0 else ξ a
        let α := (V *ᵥ w) k
        oscillatorCharacteristic (p⁻¹ • H x ρ.coefficients) ξ =
          Complex.exp (-(((w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2 - α^2 / v) : ℝ) : ℂ) / 4 +
            Complex.I * (((d ⬝ᵥ w + α * (x 0 - d k) / v) : ℝ) : ℂ)) := by
  apply homodyne_reset_gaussian_core j H hH ρ V hV d hv hρ
  · intro σ
    apply characteristic_continuity_relabel σ
    intro n τ
    have h := BosonicLearn.husimi_fourier τ
    exact stateCharacteristicContinuous (BosonicLearn.husimiQ τ.coefficients) h.2.2.2.1 h.2.2.2.2
  · intro m n
    exact (BosonicLearn.displacementMatrix_unitary 0 m n).2.1

end GaussRepeaterNoGo
