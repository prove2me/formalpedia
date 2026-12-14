-- Prove2me | solution 1 for GaussRepeaterNoGo.gaussian_branch_operator_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:08:40.264109+00:00
-- url     : https://prove2.me/submissions/71770b0e-6386-48eb-96e1-81defd3abf42

import Mathlib
import Theorems.hex_a3.hex_ce.Thm_GaussRepeaterNoGo_instrument_on_density_countable_ancilla
import Theorems.hex_09.hex_9c.Thm_GaussRepeaterNoGo_traceClassChannel_map_density_countable_ancilla
import Theorems.hex_72.hex_fb.Thm_GaussRepeaterNoGo_lemma_5
import Theorems.hex_e3.hex_06.Thm_GaussRepeaterNoGo_symplectic_weyl_isometric_realization
import Theorems.hex_c8.hex_a4.Thm_BosonicLearn_effect_trace_pairing
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Theorems.hex_ef.hex_96.Thm_BosonicLearn_state_ext_characteristic
import Theorems.hex_28.hex_63.Thm_BosonicLearn_gaussianState_exists_of_le
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
import Theorems.hex_31.hex_cb.Thm_QAlgorithms_Papers_Independent_Frontier30_P08_physicality_williamson
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_e8.hex_a2.Def_GaussRepeaterNoGo_GaussOpQCM
import Definitions.hex_06.hex_7c.Def_GaussRepeaterNoGo_LinkSetup

open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClassChannel tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance OscillatorKernel oscillatorCharacteristic)

open scoped ENNReal ComplexOrder
open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion tensorApply IsTraceClassChannel State)

namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass tensorApply)

namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor


open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor


namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor

namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor


namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity tensorApply)

namespace GaussRepeaterNoGo.OperatorFactor

noncomputable def realTrace {I : Type} (M : Matrix I I ℂ) : ℝ := ∑' i, (M i i).re

lemma sum_reDiag {I : Type} {M : Matrix I I ℂ} (h : IsTraceClass M) :
    Summable fun i => (M i i).re := Complex.reCLM.summable (diagonal_summable h)

lemma posOp_diag_nonneg {I : Type} {M : Matrix I I ℂ} (h : IsPosOp M) (i : I) : 0 ≤ (M i i).re :=
  (RCLike.nonneg_iff.mp (finite_quad_posSemidef h).diag_nonneg).1

lemma realTrace_nonneg {I : Type} {M : Matrix I I ℂ} (h : IsPosOp M) : 0 ≤ realTrace M :=
  tsum_nonneg (posOp_diag_nonneg h)

lemma entry_sq_le_diag {I : Type} {M : Matrix I I ℂ} (hP : IsPosOp M) (i j : I) :
    ‖M i j‖^2 ≤ (M i i).re * (M j j).re := by
  classical
  let e : Fin 2 → I := ![i,j]
  have hd := ((finite_quad_posSemidef hP).submatrix e).det_nonneg
  have hij : M j i = star (M i j) := ((finite_quad_posSemidef hP).isHermitian.apply j i).symm
  have hii : M i i = ((M i i).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (hP {i} (fun _ => 1)).1
  have hjj : M j j = ((M j j).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (hP {j} (fun _ => 1)).1
  rw [Matrix.det_fin_two] at hd
  change 0 ≤ M i i * M j j - M i j * M j i at hd
  rw [hij,hii,hjj,Complex.star_def,Complex.mul_conj, ← Complex.sq_norm,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub] at hd
  exact sub_nonneg.mp (RCLike.ofReal_nonneg.mp hd)
lemma entry_norm_le_realTrace {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) (hP : IsPosOp M) (i j : I) :
    ‖M i j‖ ≤ realTrace M := by
  have hsq := entry_sq_le_diag hP i j
  have hbound (k : I) : (M k k).re ≤ realTrace M := (sum_reDiag hM).le_tsum k (fun _ _ => posOp_diag_nonneg hP _)
  have hle : ‖M i j‖^2 ≤ (realTrace M)^2 := hsq.trans
    (by simpa [pow_two] using mul_le_mul (hbound i) (hbound j) (posOp_diag_nonneg hP j) (realTrace_nonneg hP))
  exact (sq_le_sq₀ (norm_nonneg _) (realTrace_nonneg hP)).mp hle

lemma posOp_add {I : Type} {M N : Matrix I I ℂ} (hM : IsPosOp M) (hN : IsPosOp N) : IsPosOp (M+N) :=
  posSemidef_finite_quad ((finite_quad_posSemidef hM).add (finite_quad_posSemidef hN))

lemma realTrace_add {I : Type} {M N : Matrix I I ℂ} (hM : IsTraceClass M) (hN : IsTraceClass N) :
    realTrace (M+N) = realTrace M + realTrace N := by
  simp only [realTrace, Matrix.add_apply, Complex.add_re, (sum_reDiag hM).tsum_add (sum_reDiag hN)]

lemma realTrace_real_smul {I : Type} (r : ℝ) (M : Matrix I I ℂ) :
    realTrace ((r : ℂ) • M) = r * realTrace M := by
  simp only [realTrace, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, tsum_mul_left]

lemma realTrace_mono {I : Type} {M N : Matrix I I ℂ} (hM : IsTraceClass M) (hN : IsTraceClass N)
    (hMN : IsPosOp (N - M)) : realTrace M ≤ realTrace N := by
  apply (sum_reDiag hM).tsum_le_tsum _ (sum_reDiag hN)
  intro i
  have := posOp_diag_nonneg hMN i
  simpa [sub_nonneg] using this

lemma zero_of_positive_trace_zero {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M)
    (hP : IsPosOp M) (h0 : realTrace M = 0) : M = 0 := by
  ext i j
  exact norm_le_zero_iff.mp (by simpa [h0] using entry_norm_le_realTrace hM hP i j)

private def unitAncilla (I : Type) : I × Fin 1 ≃ I where
  toFun := Prod.fst
  invFun := fun i => (i,0)
  left_inv := fun ⟨_i,j⟩ => Prod.ext rfl (Subsingleton.elim 0 j)
  right_inv := fun _ => rfl

lemma ae_instrument_positive {Ω I J : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} {M : Matrix I I ℂ} (hT : IsInstrument T)
    (hM : IsTraceClass M) (hP : IsPosOp M) : ∀ᵐ x, IsPosOp (T x M) := by
  let e := unitAncilla I
  let f := unitAncilla J
  let A := M.submatrix e e
  have hA := traceClass_corner hM e e e.injective e.injective
  have hAp : IsPosOp A := posSemidef_finite_quad ((finite_quad_posSemidef hP).submatrix e)
  filter_upwards [hT.completelyPositive 1 A hA hAp] with x hx
  exact posSemidef_finite_quad ((finite_quad_posSemidef hx).submatrix f.symm)

lemma posOp_real_smul {I : Type} (r : ℝ) (hr : 0 ≤ r) {M : Matrix I I ℂ} (hM : IsPosOp M) :
    IsPosOp ((r : ℂ) • M) := by
  intro s z
  have he : (∑ i ∈ s, ∑ j ∈ s, star (z i) * ((r : ℂ) • M) i j * z j) =
      (r : ℂ) * (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j) := by
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [he,Complex.im_ofReal_mul,Complex.re_ofReal_mul,(hM s z).1,mul_zero]
  exact ⟨rfl, mul_nonneg hr (hM s z).2⟩

/-- A positive trace-class input has integrated output trace equal to its original trace. -/
theorem instrument_integrated_pos_trace {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {M : Matrix I I ℂ} (hM : IsTraceClass M) (hP : IsPosOp M) :
    (∫⁻ x, ENNReal.ofReal (realTrace (T x M))) = ENNReal.ofReal (realTrace M) := by
  let p := realTrace M
  rcases (realTrace_nonneg hP).eq_or_lt with hp | hp
  · have hM0 := zero_of_positive_trace_zero hM hP hp.symm
    have he := hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero
    rw [hM0]
    have hr : (fun x => ENNReal.ofReal (realTrace (T x 0))) =ᵐ[volume] 0 := by
      filter_upwards [he] with x hx
      have hxx : T x 0 = 0 := by simpa using hx
      simp [hxx,realTrace]
    rw [lintegral_congr_ae hr]
    simp [realTrace]
  · let X := ((p⁻¹ : ℝ) : ℂ) • M
    have hXtr := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hM
    have hXp : IsPosOp X := posOp_real_smul p⁻¹ (inv_nonneg.mpr hp.le) hP
    have hXd : IsDensity X := ⟨hXtr,hXp,sum_reDiag hXtr,by
      change realTrace X = 1
      rw [realTrace_real_smul, inv_mul_cancel₀ hp.ne']⟩
    have hMrep : (p : ℂ) • X = M := by
      dsimp [X]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    rw [← hMrep]
    have hmeas : Measurable (fun x => ENNReal.ofReal (realTrace (T x X))) := by
      apply Measurable.ennreal_ofReal
      exact Measurable.tsum (fun i => Complex.continuous_re.measurable.comp (hT.measurable X hXtr i i))
    have he : (fun x => ENNReal.ofReal (realTrace (T x ((p : ℂ) • X)))) =ᵐ[volume]
        fun x => ENNReal.ofReal p * ENNReal.ofReal (realTrace (T x X)) := by
      filter_upwards [hT.map_smul (p : ℂ) X hXtr] with x hx
      rw [hx, realTrace_real_smul, ENNReal.ofReal_mul hp.le]
    have hN : (∫⁻ x, ENNReal.ofReal (realTrace (T x X))) = 1 := hT.normalized X hXd
    rw [lintegral_congr_ae he, lintegral_const_mul _ hmeas, hN, mul_one, hMrep]

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix Filter
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion)

namespace GaussRepeaterNoGo.OperatorFactor

private theorem twoExponent_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def diagonalVector {I : Type} (c : I → ℂ) {b : ℝ} (_hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    (u : Hilbert I) : Hilbert I := by
  refine ⟨fun i => c i * u i, (memℓp_gen_iff twoExponent_pos).mpr ?_⟩
  have hs := (memℓp_gen_iff twoExponent_pos).mp u.property
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs ⊢
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hs.mul_left (b^2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (sq_nonneg _)

private theorem diagonalVector_norm_le {I : Type} (c : I → ℂ) {b : ℝ} (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    (u : Hilbert I) : ‖diagonalVector c hb hc u‖ ≤ b * ‖u‖ := by
  apply lp.norm_le_of_tsum_le twoExponent_pos (mul_nonneg hb (norm_nonneg _))
  rw [Real.mul_rpow hb (norm_nonneg _), lp.norm_rpow_eq_tsum twoExponent_pos u]
  have hs := (memℓp_gen_iff twoExponent_pos).mp u.property
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs ⊢
  rw [← tsum_mul_left]
  have hleft := (memℓp_gen_iff twoExponent_pos).mp (diagonalVector c hb hc u).property
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hleft
  apply hleft.tsum_le_tsum _ (hs.mul_left (b^2))
  intro i
  change ‖c i * u i‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (sq_nonneg _)

private def diagonalCongr {I : Type} (c : I → ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => c i * X i j * star (c j)

private theorem diagonalCongr_traceClass {I : Type} (c : I → ℂ) {b : ℝ} (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    {X : Matrix I I ℂ} (hX : IsTraceClass X) : IsTraceClass (diagonalCongr c X) := by
  obtain ⟨R⟩ := hX
  let E := diagonalVector c hb hc
  refine ⟨⟨fun n => E (R.left n), fun n => E (R.right n), ?_, ?_⟩⟩
  · refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_) (R.summable.mul_left (b^2))
    have hm := mul_le_mul (diagonalVector_norm_le c hb hc (R.left n)) (diagonalVector_norm_le c hb hc (R.right n))
      (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))
    exact hm.trans_eq (by ring)
  · intro i j
    simp only [diagonalCongr,R.coefficients,← tsum_mul_left,← tsum_mul_right]
    apply tsum_congr
    intro n
    change c i * (R.left n i * star (R.right n j)) * star (c j) =
      (c i * R.left n i) * star (c j * R.right n j)
    rw [star_mul]
    ring

private theorem diagonalCongr_positive {I : Type} (c : I → ℂ) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (diagonalCongr c X) := by
  intro s z
  let u (i : I) := star (c i) * z i
  have h : (∑ i ∈ s, ∑ j ∈ s, star (z i) * diagonalCongr c X i j * z j) =
      ∑ i ∈ s, ∑ j ∈ s, star (u i) * X i j * u j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [u,diagonalCongr,star_mul,star_star]
    ring
  rw [h]
  exact hX s u

/-- The finite corner of a kernel, embedded into the same coefficient space. -/
def finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  diagonalCongr (fun i => if i ∈ s then 1 else 0) X

private def outsideCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  diagonalCongr (fun i => if i ∈ s then 0 else 1) X

lemma finiteFockCorner_apply {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) (i j : I) :
    finiteFockCorner s X i j = if i ∈ s ∧ j ∈ s then X i j else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [finiteFockCorner,diagonalCongr,hi,hj]

private theorem outsideCorner_apply {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) (i j : I) :
    outsideCorner s X i j = if i ∉ s ∧ j ∉ s then X i j else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [outsideCorner,diagonalCongr,hi,hj]

lemma traceClass_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    IsTraceClass (finiteFockCorner s X) :=
  diagonalCongr_traceClass _ zero_le_one (fun i => by by_cases hi : i ∈ s <;> simp [hi]) hX

private theorem traceClass_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    IsTraceClass (outsideCorner s X) :=
  diagonalCongr_traceClass _ zero_le_one (fun i => by by_cases hi : i ∈ s <;> simp [hi]) hX

lemma positive_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (finiteFockCorner s X) := diagonalCongr_positive _ hX

private theorem positive_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (outsideCorner s X) := diagonalCongr_positive _ hX

lemma realTrace_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) :
    realTrace (finiteFockCorner s X) = ∑ i ∈ s, (X i i).re := by
  unfold realTrace
  simp only [finiteFockCorner_apply, and_self, apply_ite, Complex.zero_re]
  simpa only [Set.indicator, Finset.mem_coe] using (sum_eq_tsum_indicator (fun i => (X i i).re) s).symm

private theorem realTrace_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ}
    (hX : IsTraceClass X) : realTrace (outsideCorner s X) = realTrace X - realTrace (finiteFockCorner s X) := by
  apply eq_sub_of_add_eq
  rw [← realTrace_add (traceClass_outsideCorner s hX) (traceClass_finiteFockCorner s hX)]
  unfold realTrace
  apply tsum_congr
  intro i
  by_cases hi : i ∈ s <;> simp [finiteFockCorner_apply,outsideCorner_apply,hi]

/-- Approximate a density by a finite corner with an order decomposition whose two positive
trace-class terms have arbitrarily small total trace. -/
theorem density_finite_corner_positive_error {I : Type} [DecidableEq I]
    {X : Matrix I I ℂ} (hX : IsDensity X) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset I) (D E : Matrix I I ℂ),
      IsTraceClass D ∧ IsTraceClass E ∧ IsPosOp D ∧ IsPosOp E ∧
      X = finiteFockCorner s X + (D - E) ∧ realTrace D + realTrace E < ε := by
  let scale : ℝ := ε/4
  have hl : 0 < scale := by dsimp [scale]; positivity
  let e := ε / (2 * (3 + 2 * scale⁻¹))
  have he : 0 < e := by dsimp [e]; positivity
  have hta : realTrace X = 1 := hX.2.2.2
  have htₛ : HasSum (fun i => (X i i).re) 1 := hta ▸ (sum_reDiag hX.1).hasSum
  have hlarge := (tendsto_order.1 htₛ).1 (1-e) (by linarith)
  obtain ⟨s,hs⟩ := hlarge.exists
  let A := finiteFockCorner s X
  let B := outsideCorner s X
  have htA₁ : realTrace A ≤ 1 := by
    rw [realTrace_finiteFockCorner]
    rw [← hta]
    exact (sum_reDiag hX.1).sum_le_tsum s (fun i _ => posOp_diag_nonneg hX.2.1 i)
  have htB : realTrace B < e := by
    unfold B
    rw [realTrace_outsideCorner s hX.1, realTrace_finiteFockCorner, hta]
    linarith
  let C := diagonalCongr (fun i => if i ∈ s then (Real.sqrt scale : ℂ) else ((Real.sqrt scale)⁻¹ : ℝ)) X
  let E := (scale : ℂ) • A + ((1 + scale⁻¹ : ℝ) : ℂ) • B
  let D := C + (2 : ℂ) • B
  have hsr : 0 < Real.sqrt scale := Real.sqrt_pos.2 hl
  have hscp : (Real.sqrt scale)^2 = scale := Real.sq_sqrt hl.le
  have hinv : (Real.sqrt scale)⁻¹ ^ 2 = scale⁻¹ := by rw [inv_pow,hscp]
  have hC : IsTraceClass C := diagonalCongr_traceClass _ (b := max (Real.sqrt scale) (Real.sqrt scale)⁻¹)
    (le_trans hsr.le (le_max_left _ _)) (fun i => by
      by_cases hi : i ∈ s
      · rw [if_pos hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsr.le]
        exact le_max_left _ _
      · rw [if_neg hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsr.le)]
        exact le_max_right _ _) hX.1
  have hA := traceClass_finiteFockCorner s hX.1
  have hB := traceClass_outsideCorner s hX.1
  have hpA := positive_finiteFockCorner s hX.2.1
  have hpB := positive_outsideCorner s hX.2.1
  have hD : IsTraceClass D := traceClass_add hC (traceClass_scalar _ hB)
  have hE : IsTraceClass E := traceClass_add (traceClass_scalar _ hA) (traceClass_scalar _ hB)
  refine ⟨s,D,E,hD,hE, posOp_add (diagonalCongr_positive _ hX.2.1)
    (posOp_real_smul 2 zero_le_two hpB), posOp_add (posOp_real_smul scale hl.le hpA)
    (posOp_real_smul _ (by positivity) hpB),?_,?_⟩
  · ext i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp only [A,B,C,D,E,finiteFockCorner_apply,outsideCorner_apply,diagonalCongr,hi,hj,
        not_true_eq_false,not_false_eq_true,and_true,and_false,false_and,if_true,if_false,
        Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.star_def,Complex.conj_ofReal,
        zero_mul,mul_zero,add_zero,zero_add,sub_zero]
    · have hzc : (Real.sqrt scale : ℂ)^2 = (scale : ℂ) := by exact_mod_cast hscp
      linear_combination -X i j * hzc
    · have hzc : (Real.sqrt scale : ℂ) * ((Real.sqrt scale)⁻¹ : ℝ) = 1 := by exact_mod_cast mul_inv_cancel₀ hsr.ne'
      linear_combination -X i j * hzc
    · have hzc : ((Real.sqrt scale)⁻¹ : ℝ) * (Real.sqrt scale : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hsr.ne'
      linear_combination -X i j * hzc
    · have hzc : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ)^2 = ((scale⁻¹ : ℝ) : ℂ) := by exact_mod_cast hinv
      push_cast at hzc ⊢
      linear_combination -X i j * hzc
  · have htC : realTrace C = scale * realTrace A + scale⁻¹ * realTrace B := by
      rw [← realTrace_real_smul scale, ← realTrace_real_smul scale⁻¹,
        ← realTrace_add (traceClass_scalar _ hA) (traceClass_scalar _ hB)]
      unfold realTrace
      apply tsum_congr
      intro i
      by_cases hi : i ∈ s
      · have hzc : (Real.sqrt scale : ℂ)^2 = (scale : ℂ) := by exact_mod_cast hscp
        have eq : C i i = (((scale : ℂ) • A + ((scale⁻¹ : ℝ) : ℂ) • B)) i i := by
          simp [C,diagonalCongr,A,B,finiteFockCorner_apply,outsideCorner_apply,hi,Complex.star_def]
          linear_combination X i i * hzc
        rw [eq]
      · have hzc : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ)^2 = ((scale⁻¹ : ℝ) : ℂ) := by exact_mod_cast hinv
        have eq : C i i = (((scale : ℂ) • A + ((scale⁻¹ : ℝ) : ℂ) • B)) i i := by
          simp [C,diagonalCongr,A,B,finiteFockCorner_apply,outsideCorner_apply,hi,Complex.star_def]
          push_cast at hzc ⊢
          linear_combination X i i * hzc
        rw [eq]
    have hEa : realTrace E = scale * realTrace A + (1+scale⁻¹) * realTrace B := by
      change realTrace ((scale : ℂ) • A + ((1+scale⁻¹ : ℝ) : ℂ) • B) = _
      rw [realTrace_add (traceClass_scalar (scale : ℂ) (show IsTraceClass A from hA))
        (traceClass_scalar (((1+scale⁻¹ : ℝ) : ℂ)) (show IsTraceClass B from hB)), realTrace_real_smul, realTrace_real_smul]
    have hDa : realTrace D = realTrace C + 2 * realTrace B := by
      change realTrace (C + (2 : ℂ) • B) = _
      rw [realTrace_add hC (traceClass_scalar (2 : ℂ) (show IsTraceClass B from hB)),
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, realTrace_real_smul]
    rw [hEa,hDa,htC]
    have hbnd := mul_lt_mul_of_pos_left htB (show 0 < 3 + 2*scale⁻¹ by positivity)
    have hf : (3+2*scale⁻¹) * e = ε/2 := by unfold e; field_simp
    have hAA := mul_le_mul_of_nonneg_left htA₁ hl.le
    rw [hf] at hbnd
    dsimp [scale] at hbnd hAA ⊢
    linarith only [hbnd,hAA]

end GaussRepeaterNoGo.OperatorFactor

namespace GaussRepeaterNoGo.OperatorFactor

/-- A dense orbit and another orbit with its Gram kernel determine an isometric intertwiner.
The common scalar action is the phase in the Weyl relation when the orbits consist of
Weyl displacements of the vacuum and a symplectically transformed vacuum. -/
theorem isometric_intertwiner_of_dense_gram {ι J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f g : ι → H) (hd : Dense (Submodule.span ℂ (Set.range f) : Set H))
    (hGram : ∀ i k, inner ℂ (f i) (f k) = inner ℂ (g i) (g k))
    (A B : J → H →L[ℂ] H) (shift : J → ι → ι) (phase : J → ι → ℂ)
    (hA : ∀ j i, A j (f i) = phase j i • f (shift j i))
    (hB : ∀ j i, B j (g i) = phase j i • g (shift j i)) :
    ∃ U : H →ₗᵢ[ℂ] H, (∀ i, U (f i) = g i) ∧ ∀ j x, U (A j x) = B j (U x) := by
  classical
  let F := Finsupp.linearCombination ℂ f
  let G := Finsupp.linearCombination ℂ g
  have hFD : DenseRange F := by
    change Dense (LinearMap.range F : Set H)
    rwa [Finsupp.range_linearCombination]
  have hNorm (a : ι →₀ ℂ) : ‖G a‖ = ‖F a‖ := by
    have h : inner ℂ (G a) (G a) = inner ℂ (F a) (F a) := by
      simp only [F,G,Finsupp.linearCombination_apply,Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hGram]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    change ((‖G a‖ : ℝ) : ℂ)^2 = ((‖F a‖ : ℝ) : ℂ)^2 at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact_mod_cast h
  let T := G.extendOfNorm F
  have hTF (a : ι →₀ ℂ) : T (F a) = G a :=
    LinearMap.extendOfNorm_eq hFD ⟨1, fun b => by simp [hNorm b]⟩ a
  have hTN (x : H) : ‖T x‖ = ‖x‖ := by
    refine hFD.induction (fun x hx => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
    obtain ⟨a,rfl⟩ := hx
    rw [hTF,hNorm]
  let U : H →ₗᵢ[ℂ] H := ⟨T.toLinearMap,hTN⟩
  have hU (i : ι) : U (f i) = g i := by
    simpa [F,G,U] using hTF (Finsupp.single i 1)
  refine ⟨U,hU,fun j x => ?_⟩
  have hLin : (T.comp (A j)).toLinearMap.comp F = ((B j).comp T).toLinearMap.comp F := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      F, Finsupp.linearCombination_single, map_smul]
    change c • U (A j (f i)) = c • B j (U (f i))
    rw [hA, map_smul, hU, hU, hB]
  refine hFD.induction (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
  obtain ⟨a,rfl⟩ := hy
  exact DFunLike.congr_fun hLin a

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo.OperatorFactor

noncomputable def numberBasis (I : Type) : HilbertBasis I ℂ (Hilbert I) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

private theorem numberBasis_apply {I : Type} [DecidableEq I] (i j : I) :
    numberBasis I i j = if j = i then 1 else 0 := by
  rw [← (numberBasis I).repr_symm_single i]
  change lp.single (E := fun _ : I => ℂ) 2 i (1 : ℂ) j = _
  simp [lp.single_apply,Pi.single_apply]

/-- A kernel whose columns have Kronecker Gram matrix acts isometrically on the full occupation space. -/
theorem kernel_isometry_of_orthonormal_columns {I : Type} [DecidableEq I] (M : Matrix I I ℂ)
    (hM : ∀ i j, HasSum (fun k => star (M k i) * M k j) (if i = j then 1 else 0)) :
    ∃ U : Hilbert I →ₗᵢ[ℂ] Hilbert I, ∀ x i, HasSum (fun j => M i j * x j) (U x i) := by
  have hs (j : I) : Summable (fun k => ‖M k j‖ ^ (2 : ℝ≥0∞).toReal) := by
    have h := Complex.reCLM.hasSum (hM j j)
    simpa only [Complex.reCLM_apply, Complex.star_def, if_pos rfl, Complex.one_re, mul_comm,
      Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, ENNReal.toReal_ofNat, Real.rpow_two] using h.summable
  let g (j : I) : Hilbert I := ⟨fun k => M k j, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (hs j)⟩
  let f := numberBasis I
  have hGram (i j : I) : inner ℂ (f i) (f j) = inner ℂ (g i) (g j) := by
    rw [orthonormal_iff_ite.mp f.orthonormal]
    rw [lp.inner_eq_tsum]
    rw [← (hM i j).tsum_eq]
    apply tsum_congr
    intro k
    rw [RCLike.inner_apply]
    change star (M k i) * M k j = M k j * star (M k i)
    ac_rfl
  have hf : Dense (Submodule.span ℂ (Set.range f) : Set (Hilbert I)) := by
    rw [dense_iff_closure_eq]
    change ((Submodule.span ℂ (Set.range f)).topologicalClosure : Set (Hilbert I)) = _
    rw [f.dense_span]
    rfl
  obtain ⟨U,hU,_⟩ := isometric_intertwiner_of_dense_gram (J := Empty) f g hf hGram
    Empty.elim Empty.elim (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
  refine ⟨U,fun x i => ?_⟩
  have h := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).hasSum (U.toContinuousLinearMap.hasSum (f.hasSum_repr x))
  refine h.congr_fun fun j => ?_
  have hj : f.repr x j = x j := rfl
  change M i j * x j = (U (f.repr x j • f j)) i
  rw [map_smul,hU,hj]
  change M i j * x j = x j * M i j
  ac_rfl

noncomputable def productDisplacement {I : Type} [Fintype I] (a : I → ℂ) :
    Matrix (Occupation I) (Occupation I) ℂ := fun u v => ∏ j, displacementMatrix (a j) (u j) (v j)

private theorem productDisplacement_columns {I : Type} [Fintype I] [DecidableEq I] (a : I → ℂ)
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j)))
    (u v : Occupation I) :
    HasSum (fun w => star (productDisplacement a w u) * productDisplacement a w v) (if u = v then 1 else 0) := by
  have hleft (w : Occupation I) : productDisplacement (-a) u w = star (productDisplacement a w u) := by
    unfold productDisplacement
    simp [star_prod,hStar]
  have hr (j : I) : (-a j * star (a j) - star (-a j) * a j) / 2 = 0 := by
    simp only [star_neg]
    ring
  have h := hMul (-a) a u v
  simp only [hleft,hr,Complex.exp_zero,one_mul,Pi.neg_apply,neg_add_cancel,hZero] at h
  by_cases huv : u = v
  · subst v
    simpa using h
  · obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by simpa [funext_iff] using huv
    have hp : (∏ j, if u j = v j then (1 : ℂ) else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [hp] at h
    simpa [huv] using h

/-- The product of number-basis Weyl matrices gives an actual isometric operator in the full Fock space. -/
theorem product_displacement_isometric_action_core {I : Type} [Fintype I] [DecidableEq I]
    (a : I → ℂ)
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j))) :
    ∃ U : Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I),
      ∀ x u, HasSum (fun v => productDisplacement a u v * x v) (U x u) :=
  kernel_isometry_of_orthonormal_columns _ (productDisplacement_columns a hStar hZero hMul)

noncomputable def displacementPhase {I : Type} [Fintype I] (a b : I → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

theorem matrix_action_on_number {I : Type} [DecidableEq I] (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (hU : ∀ x i, HasSum (fun j => M i j * x j) (U x i)) (i j : I) :
    U (numberBasis I j) i = M i j := by
  have h := (hU (numberBasis I j) i).tsum_eq.symm
  rw [h, tsum_eq_single j]
  · simp [numberBasis_apply]
  · intro k hk
    simp [numberBasis_apply,hk]

/-- A Fock-space action of all displacement kernels satisfying the Weyl multiplication law. -/
theorem product_displacement_weyl_action_core {I : Type} [Fintype I] [DecidableEq I]
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j))) :
    ∃ W : (I → ℂ) → Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I),
      (∀ a x u, HasSum (fun v => productDisplacement a u v * x v) (W a x u)) ∧
      W 0 = LinearIsometry.id ∧
      ∀ a b x, W a (W b x) = displacementPhase a b • W (a+b) x := by
  classical
  choose W hW using fun a => product_displacement_isometric_action_core a hStar hZero hMul
  have hcol (a : I → ℂ) (u v : Occupation I) := matrix_action_on_number _ (W a) (hW a) u v
  have h0 (u v : Occupation I) : productDisplacement 0 u v = if u = v then 1 else 0 := by
    unfold productDisplacement
    simp only [Pi.zero_apply,hZero]
    split_ifs with huv
    · subst v; simp
    · obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by simpa [funext_iff] using huv
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  refine ⟨W,hW,?_,?_⟩
  · ext x u
    have hx := (hW 0 x u).tsum_eq.symm
    change W 0 x u = x u
    rw [hx,tsum_eq_single u]
    · simp [h0]
    · intro v hv
      simp [h0, Ne.symm hv]
  · intro a b x
    have he (v : Occupation I) : W a (W b (numberBasis (Occupation I) v)) =
        displacementPhase a b • W (a+b) (numberBasis (Occupation I) v) := by
      ext u
      change W a (W b (numberBasis (Occupation I) v)) u =
          displacementPhase a b * W (a+b) (numberBasis (Occupation I) v) u
      rw [hcol (a+b)]
      have h := hW a (W b (numberBasis (Occupation I) v)) u
      simp_rw [hcol b] at h
      refine h.unique ?_
      simpa only [displacementPhase,productDisplacement,← Finset.prod_mul_distrib,Pi.add_apply] using hMul a b u v
    let F := (W a).toContinuousLinearMap.comp (W b).toContinuousLinearMap
    let G := displacementPhase a b • (W (a+b)).toContinuousLinearMap
    have hx := (numberBasis (Occupation I)).hasSum_repr x
    have hF := F.hasSum hx
    have hG := G.hasSum hx
    change F x = G x
    apply hF.unique
    exact hG.congr_fun (fun v => by
      rw [map_smul,map_smul]
      exact congrArg (fun w : Hilbert (Occupation I) => (numberBasis (Occupation I)).repr x v • w) (he v))


end GaussRepeaterNoGo.OperatorFactor

open Matrix Filter
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass NuclearExpansion)

namespace GaussRepeaterNoGo.OperatorFactor

private theorem lpTwo_real_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private theorem sqrt_diag_sq {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M) (i : I) :
    (Real.sqrt ((M i i).re))^2 = (M i i).re := Real.sq_sqrt (posOp_diag_nonneg hp i)

private noncomputable def sqrtDiagVector {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : Hilbert I := by
  refine ⟨fun i => ((Real.sqrt (M i i).re : ℝ) : ℂ), (memℓp_gen_iff lpTwo_real_pos).mpr ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.toReal_ofNat, Real.rpow_two, sqrt_diag_sq hp] using hs

private theorem diagVector_bound {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (i j : I) :
    ‖M i j‖ ≤ ‖sqrtDiagVector hp hs i‖ * ‖sqrtDiagVector hp hs j‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  change ‖M i j‖^2 ≤ ‖(Real.sqrt (M i i).re : ℂ)‖^2 * ‖(Real.sqrt (M j j).re : ℂ)‖^2
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),sqrt_diag_sq hp] using entry_sq_le_diag hp i j

private theorem lpTwo_holder : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
  simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two

private theorem psdRow_summable {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) (i : I) :
    Summable fun j => ‖M i j * u j‖ := by
  let w := sqrtDiagVector hp hs
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) ((lp.summable_mul lpTwo_holder w u).mul_left ‖w i‖)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (diagVector_bound hp hs i j) (norm_nonneg _)

private theorem psdRow_bound {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) (i : I) :
    ‖∑' j, M i j * u j‖ ≤ ‖sqrtDiagVector hp hs i‖ * (‖sqrtDiagVector hp hs‖ * ‖u‖) := by
  let w := sqrtDiagVector hp hs
  refine (norm_tsum_le_tsum_norm (psdRow_summable hp hs u i)).trans ?_
  calc
    _ ≤ ∑' j, ‖w i‖ * (‖w j‖ * ‖u j‖) := (psdRow_summable hp hs u i).tsum_le_tsum
      (fun j => by rw [norm_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (diagVector_bound hp hs i j) (norm_nonneg _))
      ((lp.summable_mul lpTwo_holder w u).mul_left _)
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (lp.tsum_mul_le_mul_norm' lpTwo_holder w u) (norm_nonneg _)

private noncomputable def psdKernelApply {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) : Hilbert I := by
  let w := sqrtDiagVector hp hs
  let b := ‖w‖ * ‖u‖
  refine ⟨fun i => ∑' j, M i j * u j, (memℓp_gen_iff lpTwo_real_pos).mpr ?_⟩
  have hsum := (memℓp_gen_iff lpTwo_real_pos).mp w.property
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hsum ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hsum.mul_right (b^2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (psdRow_bound hp hs u i) 2

private theorem psdKernelApply_norm {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) :
    ‖psdKernelApply hp hs u‖ ≤ ‖sqrtDiagVector hp hs‖ ^ 2 * ‖u‖ := by
  let w := sqrtDiagVector hp hs
  let b := ‖w‖ * ‖u‖
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [pow_two,mul_assoc]
  change ‖psdKernelApply hp hs u‖ ≤ ‖w‖ * b
  apply lp.norm_le_of_tsum_le lpTwo_real_pos (mul_nonneg (norm_nonneg _) hb)
  rw [Real.mul_rpow (norm_nonneg _) hb, lp.norm_rpow_eq_tsum lpTwo_real_pos w, ← tsum_mul_right]
  have h1 := (memℓp_gen_iff lpTwo_real_pos).mp (psdKernelApply hp hs u).property
  have h2 := ((memℓp_gen_iff lpTwo_real_pos).mp w.property).mul_right (b ^ (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h1 h2 ⊢
  refine h1.tsum_le_tsum (fun i => ?_) h2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (psdRow_bound hp hs u i) 2

private noncomputable def psdKernelOperator {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : Hilbert I →L[ℂ] Hilbert I :=
  (show Hilbert I →ₗ[ℂ] Hilbert I from {
    toFun := psdKernelApply hp hs
    map_add' := by
      intro u v
      apply Subtype.ext
      funext i
      change (∑' j, M i j * (u j + v j)) = (∑' j, M i j * u j) + ∑' j, M i j * v j
      simp_rw [mul_add]
      exact (psdRow_summable hp hs u i).of_norm.tsum_add (psdRow_summable hp hs v i).of_norm
    map_smul' := by
      intro c u
      apply Subtype.ext
      funext i
      change (∑' j, M i j * (c * u j)) = c * ∑' j, M i j * u j
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by ring }).mkContinuous _ (psdKernelApply_norm hp hs)

private theorem psdKernelOperator_basis {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (i j : I) : psdKernelOperator hp hs (numberBasis I j) i = M i j := by
  classical
  change (∑' k, M i k * (numberBasis I j) k) = _
  have h (k : I) : (numberBasis I j) k = if k = j then 1 else 0 := by
    rw [← (numberBasis I).repr_symm_single j]
    change lp.single (E := fun _ : I => ℂ) 2 j (1 : ℂ) k = _
    simp [lp.single_apply,Pi.single_apply]
  rw [tsum_eq_single j]
  · simp [h]
  · intro k hk
    simp [h,hk]

private theorem psdKernelOperator_positive {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : (psdKernelOperator hp hs).IsPositive := by
  classical
  let A := psdKernelOperator hp hs
  let b := numberBasis I
  have hEntry (i j : I) : inner ℂ (b i) (A (b j)) = M i j := by
    rw [← b.repr_symm_single i]
    change inner ℂ (lp.single (E := fun _ : I => ℂ) 2 i 1) (A (b j)) = _
    rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    exact psdKernelOperator_basis hp hs i j
  have hnonneg (u : Hilbert I) : 0 ≤ inner ℂ u (A u) := by
    let S := {z : ℂ | 0 ≤ z}
    have hclosed : IsClosed S := by
      change IsClosed {z : ℂ | 0 ≤ z}
      have he : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
        ext z
        change 0 ≤ z ↔ 0 ≤ z.re ∧ z.im = 0
        exact RCLike.nonneg_iff
      rw [he]
      exact (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const)
    have ht := b.hasSum_repr u
    apply hclosed.mem_of_tendsto ((by fun_prop : Continuous fun y : Hilbert I => inner ℂ y (A y)).continuousAt.tendsto.comp ht)
    apply Filter.Eventually.of_forall
    intro s
    change 0 ≤ inner ℂ (∑ i ∈ s, b.repr u i • b i) (A (∑ i ∈ s, b.repr u i • b i))
    have he : inner ℂ (∑ i ∈ s, b.repr u i • b i) (A (∑ i ∈ s, b.repr u i • b i)) =
        ∑ i ∈ s, ∑ j ∈ s, star (b.repr u i) * M i j * b.repr u j := by
      rw [map_sum,sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,inner_smul_left,inner_smul_right,hEntry]
      change star (b.repr u i) * (b.repr u j * M i j) = _
      ring
    rw [he]
    exact RCLike.nonneg_iff.mpr ⟨(hp s (b.repr u)).2,(hp s (b.repr u)).1⟩
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff A).mp
  apply (LinearMap.isPositive_iff_complex A.toLinearMap).mpr
  intro u
  have h := hnonneg u
  have he : star (inner ℂ u (A u)) = inner ℂ (A u) u := inner_conj_symm _ _
  obtain ⟨h₁',h₂'⟩ := RCLike.nonneg_iff.mp h
  have h' : 0 ≤ inner ℂ (A u) u := by
    rw [← he]
    apply RCLike.nonneg_iff.mpr
    refine ⟨h₁',?_⟩
    change (star (inner ℂ u (A u))).im = 0
    rw [Complex.star_def, Complex.conj_im]
    exact neg_eq_zero.mpr h₂'
  obtain ⟨h₁,h₂⟩ := RCLike.nonneg_iff.mp h'
  exact ⟨Complex.ext rfl h₂.symm,h₁⟩

private theorem positive_operator_square_root {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : A.IsPositive) :
    ∃ B : H →L[ℂ] H, IsSelfAdjoint B ∧ B * B = A := by
  obtain ⟨B,hB,_,hBB⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hA.isSelfAdjoint hA.spectrumRestricts
  exact ⟨B,hB,hBB⟩

set_option maxHeartbeats 350000 in
/-- A positive number-basis kernel with finite diagonal mass is nuclear. The positive
square root of its bounded operator gives a summable rank-one expansion. -/
theorem positive_gram_expansion {I : Type} [Countable I] {M : Matrix I I ℂ}
    (hp : IsPosOp M) (hs : Summable (fun i => (M i i).re)) :
    ∃ f : ℕ → Hilbert I, Summable (fun k => ‖f k‖ * ‖f k‖) ∧
      (∑' k, ‖f k‖ * ‖f k‖) = realTrace M ∧
      (∀ i j, M i j = ∑' k, f k i * star (f k j)) := by
  classical
  letI : Encodable I := Encodable.ofCountable I
  let A := psdKernelOperator hp hs
  let b := numberBasis I
  have hA : A.IsPositive := psdKernelOperator_positive hp hs
  obtain ⟨B,hB,hBB⟩ := positive_operator_square_root A hA
  have hBs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB

  have hcoord (x : Hilbert I) (i : I) : inner ℂ (b i) x = x i := (b.repr_apply_apply x i).symm
  let v (i : I) := B (b i)
  have hsymm (x y : Hilbert I) : inner ℂ (B x) y = inner ℂ x (B y) := hBs x y
  have hG (i j : I) : inner ℂ (v i) (v j) = M i j := calc
    _ = inner ℂ (b i) (B (B (b j))) := hsymm (b i) (B (b j))
    _ = inner ℂ (b i) (A (b j)) := congrArg (fun Q : Hilbert I →L[ℂ] Hilbert I =>
      inner ℂ (b i) (Q (b j))) hBB
    _ = A (b j) i := hcoord _ _
    _ = _ := psdKernelOperator_basis hp hs i j
  have hG' (i j : I) : HasSum (fun k => v k i * star (v k j)) (M i j) := by
    rw [← hG]
    refine (b.hasSum_inner_mul_inner (v i) (v j)).congr_fun fun k => ?_
    have h₁ : inner ℂ (v i) (b k) = v k i :=
      (hsymm (b i) (b k)).trans (hcoord _ _)
    have h₂ : inner ℂ (b k) (v j) = star (v k j) :=
      ((hsymm (b k) (b j)).symm.trans (inner_conj_symm _ _).symm).trans
        (congrArg star (hcoord _ _))
    exact (congrArg₂ (· * ·) h₁ h₂).symm
  have hv (i : I) : ‖v i‖ * ‖v i‖ = (M i i).re := by
    have hi : inner ℂ (v i) (v i) = ((‖v i‖ : ℝ) : ℂ)^2 := inner_self_eq_norm_sq_to_K _
    have he := congrArg Complex.re (hi.symm.trans (hG i i))
    simpa only [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using he
  let f : ℕ → Hilbert I := Function.extend Encodable.encode v 0
  have hf (i : I) : f (Encodable.encode i) = v i := Function.Injective.extend_apply Encodable.encode_injective _ _ _
  have hzero (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : f k = 0 :=
    Function.extend_apply' _ _ _ hk
  have hsum : HasSum (fun k => ‖f k‖ * ‖f k‖) (realTrace M) := by
    have he (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : ‖f k‖ * ‖f k‖ = 0 := by
      rw [hzero k hk,norm_zero,zero_mul]
    apply (Encodable.encode_injective.hasSum_iff he).mp
    refine hs.hasSum.congr_fun fun i => ?_
    change ‖f (Encodable.encode i)‖ * ‖f (Encodable.encode i)‖ = (M i i).re
    exact (congrArg (fun u : Hilbert I => ‖u‖ * ‖u‖) (hf i)).trans (hv i)
  refine ⟨f,hsum.summable,hsum.tsum_eq,fun i j => ?_⟩
  have hzero' (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : f k i * star (f k j) = 0 := by
    simp [hzero k hk]
  have hsum' : HasSum (fun k => f k i * star (f k j)) (M i j) := by
    apply (Encodable.encode_injective.hasSum_iff hzero').mp
    refine (hG' i j).congr_fun fun k => ?_
    change f (Encodable.encode k) i * star (f (Encodable.encode k) j) = v k i * star (v k j)
    exact congrArg (fun u : Hilbert I => u i * star (u j)) (hf k)
  exact hsum'.tsum_eq.symm

theorem traceClass_of_positive_summable_diag {I : Type} [Countable I] {M : Matrix I I ℂ}
    (hp : IsPosOp M) (hs : Summable (fun i => (M i i).re)) : IsTraceClass M := by
  obtain ⟨f,hf,_,he⟩ := positive_gram_expansion hp hs
  exact ⟨⟨f,f,hf,he⟩⟩

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion IsTraceClass)

namespace GaussRepeaterNoGo.OperatorFactor

/-- The coefficient trace of a bounded operator against a trace-class kernel. -/
noncomputable def matrixPairing {I : Type} (E X : Matrix I I ℂ) : ℂ :=
  ∑' i, ∑' j, E i j * X j i

theorem matrixPairing_summable {I : Type} (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    (∀ i, Summable fun j => E i j * X j i) ∧ Summable (fun i => ∑' j, E i j * X j i) := by
  obtain ⟨R⟩ := hX
  obtain ⟨h₁,h₂,_,_⟩ := BosonicLearn.effect_trace_pairing E W.toContinuousLinearMap hW X R
  exact ⟨h₁,h₂⟩

theorem matrixPairing_positive_norm_le {I : Type} [Countable I]
    (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X : Matrix I I ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    ‖matrixPairing E X‖ ≤ realTrace X := by
  obtain ⟨f,hf,ht,he⟩ := positive_gram_expansion hp (sum_reDiag hX)
  let R : NuclearExpansion X := ⟨f,f,hf,he⟩
  obtain ⟨_,_,hs,h⟩ := BosonicLearn.effect_trace_pairing E W.toContinuousLinearMap hW X R
  change matrixPairing E X = ∑' k, inner ℂ (f k) (W (f k)) at h
  change Summable (fun k => inner ℂ (f k) (W (f k))) at hs
  rw [h,← ht]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun k => ?_) hf)
  simpa only [LinearIsometry.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (f k) (W (f k))

theorem matrixPairing_add {I : Type} (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    matrixPairing E (X + Y) = matrixPairing E X + matrixPairing E Y := by
  obtain ⟨hX₁,hX₂⟩ := matrixPairing_summable E W hW hX
  obtain ⟨hY₁,hY₂⟩ := matrixPairing_summable E W hW hY
  unfold matrixPairing
  simp only [Matrix.add_apply,mul_add]
  simp_rw [fun i => (hX₁ i).tsum_add (hY₁ i)]
  exact hX₂.tsum_add hY₂

theorem matrixPairing_smul {I : Type} (E : Matrix I I ℂ) (c : ℂ) (X : Matrix I I ℂ) :
    matrixPairing E (c • X) = c * matrixPairing E X := by
  unfold matrixPairing
  simp only [Matrix.smul_apply,smul_eq_mul]
  simp_rw [show ∀ i j, E i j * (c * X j i) = c * (E i j * X j i) from fun i j => by ring,tsum_mul_left]

theorem matrixPairing_sub {I : Type} (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    matrixPairing E (X - Y) = matrixPairing E X - matrixPairing E Y := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ Y,
    matrixPairing_add E W hW hX (traceClass_scalar (-1) hY),matrixPairing_smul]
  ring

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion IsTraceClass)

namespace GaussRepeaterNoGo.OperatorFactor

/-- The pairing with a bounded isometry agrees with the reversed order of the
coefficient trace when the adjoint is represented by the inverse isometry. -/
theorem matrixPairing_reverse {I : Type}
    (E F : Matrix I I ℂ) (U V : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert I) (i : I), HasSum (fun j => F i j * z j) (V z i))
    (hstar : ∀ i j, star (F i j) = E j i) (hInv : ∀ z, U (V z) = z)
    {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    (∑' i, ∑' j, X i j * E j i) = matrixPairing E X := by
  classical
  obtain ⟨R⟩ := hX
  let Y : Matrix I I ℂ := fun i j => star (X j i)
  let S : NuclearExpansion Y := ⟨R.right,R.left,by simpa [mul_comm] using R.summable,fun i j => by
    change star (X j i) = ∑' n, R.right n i * star (R.left n j)
    rw [R.coefficients j i,tsum_star]
    exact tsum_congr fun n => by rw [star_mul,star_star]⟩
  have he := (BosonicLearn.effect_trace_pairing E U.toContinuousLinearMap hU X R).2.2.2
  have hf := congrArg star (BosonicLearn.effect_trace_pairing F V.toContinuousLinearMap hV Y S).2.2.2
  have hterm (i j : I) : star (F i j * Y j i) = X i j * E j i := by
    change star (F i j * star (X i j)) = X i j * E j i
    rw [star_mul,hstar,star_star]
  simp_rw [tsum_star,hterm] at hf
  change (∑' i, ∑' j, X i j * E j i) = ∑' n, star (inner ℂ (R.left n) (V (R.right n))) at hf
  have hinner (n : ℕ) : star (inner ℂ (R.left n) (V (R.right n))) =
      inner ℂ (R.right n) (U (R.left n)) := calc
    _ = inner ℂ (V (R.right n)) (R.left n) := inner_conj_symm _ _
    _ = inner ℂ (U (V (R.right n))) (U (R.left n)) := (U.inner_map_map _ _).symm
    _ = _ := congrArg (fun x : Hilbert I => inner ℂ x (U (R.left n))) (hInv _)
  exact hf.trans ((tsum_congr hinner).trans he.symm)

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (productCoeff)

namespace GaussRepeaterNoGo.OperatorFactor

private theorem kernel_column_gram {I : Type} [DecidableEq I] (E : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (i j : I) :
    HasSum (fun k => star (E k i) * E k j) (if i = j then 1 else 0) := by
  let b := numberBasis I
  have h := lp.hasSum_inner (𝕜 := ℂ) (U (b i)) (U (b j))
  have hgram : inner ℂ (U (b i)) (U (b j)) = (if i = j then 1 else 0) :=
    (U.inner_map_map (b i) (b j)).trans (orthonormal_iff_ite.mp b.orthonormal i j)
  rw [hgram] at h
  apply h.congr_fun
  intro k
  have hi := matrix_action_on_number E U hU k i
  have hj := matrix_action_on_number E U hU k j
  rw [RCLike.inner_apply]
  change star (E k i) * E k j = U (b j) k * star (U (b i) k)
  exact (congrArg₂ (fun a b : ℂ => star a * b) hi.symm hj.symm).trans (mul_comm _ _)

/-- The product matrix of two isometries defines an isometry on the basis product. -/
theorem product_kernel_isometry {I A : Type}
    (E : Matrix I I ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i)) :
    ∃ UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A),
      ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i) := by
  classical
  apply kernel_isometry_of_orthonormal_columns
  intro i j
  have H₁ := kernel_column_gram E U hU i.1 j.1
  have H₂ := kernel_column_gram G W hW i.2 j.2
  have hs := summable_mul_of_summable_norm H₁.summable.norm H₂.summable.norm
  have ht := tsum_mul_tsum_of_summable_norm H₁.summable.norm H₂.summable.norm
  rw [H₁.tsum_eq,H₂.tsum_eq] at ht
  have he : (if i.1 = j.1 then (1 : ℂ) else 0) * (if i.2 = j.2 then 1 else 0) = (if i = j then 1 else 0) := by
    simp [Prod.ext_iff]
    split <;> split <;> simp_all
  rw [he] at ht
  have h := ht.symm ▸ hs.hasSum
  exact h.congr_fun fun p => by
    unfold productCoeff
    rw [star_mul]
    ring

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (NuclearExpansion IsTraceClass IsTraceClassChannel IsDensity State tensorApply rankOne productCoeff)

namespace GaussRepeaterNoGo.OperatorFactor

/-- Conjugation in the occupation basis by a bounded isometry. -/
noncomputable def isometricConjugation {I : Type}
    (U : Matrix I I ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => matrixPairing (fun a b => star (U j a) * U i b) X

private theorem isometricEntryEffect {I : Type} (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i)) (i j : I) :
    ∃ F : Hilbert I →L[ℂ] Hilbert I,
      (∀ z a, HasSum (fun b => (star (M j a) * M i b) * z b) (F z a)) ∧
      ∀ x y, inner ℂ y (F x) = U x i * star (U y j) := by
  classical
  let v := U.toContinuousLinearMap.adjoint (numberBasis I j)
  have hj (y : Hilbert I) : inner ℂ v y = U y j := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact ((numberBasis I).repr_apply_apply (U y) j).symm
  have hv (a : I) : v a = star (M j a) := by
    have h := hj (numberBasis I a)
    rw [← inner_conj_symm, ← (numberBasis I).repr_apply_apply] at h
    have he := matrix_action_on_number M U hU j a
    change star (v a) = _ at h
    simpa only [star_star] using congrArg star (h.trans he)
  let F := ((lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).comp U.toContinuousLinearMap).smulRight v
  refine ⟨F,?_,?_⟩
  · intro z a
    have hz := (hU z i).mul_left (star (M j a))
    have hval : F z a = star (M j a) * U z i := by
      change U z i * v a = star (M j a) * U z i
      rw [hv,mul_comm]
    rw [hval]
    exact hz.congr_fun fun b => by ring
  · intro x y
    change inner ℂ y (U x i • v) = _
    rw [inner_smul_right,← inner_conj_symm, hj]
    rfl

/-- The coefficient formula can use any nuclear expansion of the input. -/
theorem isometricConjugation_expansion {I : Type} (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i))
    {X : Matrix I I ℂ} (E : NuclearExpansion X) (i j : I) :
    isometricConjugation M X i j =
      ∑' k, U (E.left k) i * star (U (E.right k) j) := by
  obtain ⟨F,hF,h⟩ := isometricEntryEffect M U hU i j
  exact (BosonicLearn.effect_trace_pairing _ F hF X E).2.2.2.trans (tsum_congr fun k => h _ _)

private theorem isometricConjugation_traceClass {I : Type} (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i))
    {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    IsTraceClass (isometricConjugation M X) := by
  obtain ⟨E⟩ := hX
  exact ⟨⟨U ∘ E.left,U ∘ E.right,by simpa using E.summable,
    isometricConjugation_expansion M U hU E⟩⟩

private theorem isometricConjugation_add {I : Type} (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i))
    {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    isometricConjugation M (X + Y) = isometricConjugation M X + isometricConjugation M Y := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  ext i j
  obtain ⟨F,hF,_⟩ := isometricEntryEffect M U hU i j
  obtain ⟨hr,hrt,_,_⟩ := BosonicLearn.effect_trace_pairing _ F hF X R
  obtain ⟨hs,hst,_,_⟩ := BosonicLearn.effect_trace_pairing _ F hF Y S
  unfold isometricConjugation matrixPairing
  simp only [Matrix.add_apply,mul_add]
  simp_rw [fun a => (hr a).tsum_add (hs a)]
  exact hrt.tsum_add hst

private theorem isometricConjugation_smul {I : Type} (M : Matrix I I ℂ) (c : ℂ)
    (X : Matrix I I ℂ) : isometricConjugation M (c • X) = c • isometricConjugation M X := by
  ext i j
  exact matrixPairing_smul _ _ _

private theorem finite_gram_positive {I : Type} (f : ℕ → Hilbert I)
    (hf : Summable (fun k => ‖f k‖ * ‖f k‖)) :
    IsPosOp (fun i j => ∑' k, f k i * star (f k j)) := by
  intro T z
  have hs (i j : I) : Summable (fun k => f k i * star (f k j)) := by
    refine Summable.of_norm_bounded hf fun k => ?_
    rw [norm_mul,norm_star]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _) (lp.norm_apply_le_norm (by norm_num) _ _)
      (norm_nonneg _) (norm_nonneg _)
  have hs' (i j : I) : Summable (fun k => star (z i) * (f k i * star (f k j)) * z j) :=
    ((hs i j).mul_left _).mul_right _
  have he : (∑ i ∈ T, ∑ j ∈ T, star (z i) * (∑' k, f k i * star (f k j)) * z j) =
      ∑' k, ∑ i ∈ T, ∑ j ∈ T, star (z i) * (f k i * star (f k j)) * z j := by
    simp only [tsum_mul_left,tsum_mul_right]
    rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hs' i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Summable.tsum_finsetSum (fun j _ => hs' i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tsum_mul_left, ← tsum_mul_right]
  have hsq (k : ℕ) : (∑ i ∈ T, ∑ j ∈ T, star (z i) * (f k i * star (f k j)) * z j) =
      (‖∑ i ∈ T, star (z i) * f k i‖ ^ 2 : ℝ) := by
    let u := ∑ i ∈ T, star (z i) * f k i
    have hu : star u = ∑ j ∈ T, star (f k j) * z j := by simp [u,star_sum,star_mul]
    calc
      _ = u * star u := by
        rw [hu]
        unfold u
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        change u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  rw [he]
  simp_rw [hsq]
  rw [← Complex.ofReal_tsum]
  exact ⟨Complex.ofReal_im _,by rw [Complex.ofReal_re]; exact tsum_nonneg fun _ => sq_nonneg _⟩

private theorem isometricConjugation_density {I : Type} [Countable I] (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i))
    {X : Matrix I I ℂ} (hX : IsDensity X) :
    IsDensity (isometricConjugation M X) := by
  classical
  obtain ⟨f,hf,ht,he⟩ := positive_gram_expansion hX.2.1 hX.2.2.1
  let E : NuclearExpansion X := ⟨f,f,hf,he⟩
  let Y := isometricConjugation M X
  have hY : IsTraceClass Y := isometricConjugation_traceClass M U hU hX.1
  have hEntry (i j : I) : Y i j = ∑' k, U (f k) i * star (U (f k) j) :=
    isometricConjugation_expansion M U hU E i j
  refine ⟨hY,?_,sum_reDiag hY,?_⟩
  · have hp := finite_gram_positive (U ∘ f) (by simpa using hf)
    have heY : Y = (fun i j => ∑' k, U (f k) i * star (U (f k) j)) := funext fun i => funext fun j => hEntry i j
    change IsPosOp Y
    rw [heY]
    exact hp
  · let E' : NuclearExpansion Y := ⟨U ∘ f,U ∘ f,by simpa using hf,hEntry⟩
    have hid : ∀ (z : Hilbert I) (i : I),
        HasSum (fun j => (1 : Matrix I I ℂ) i j * z j) (z i) := by
      classical
      intro z i
      refine (hasSum_ite_eq i (z i)).congr_fun fun j => ?_
      by_cases h : j = i
      · subst j; simp
      · simp [Matrix.one_apply,h,Ne.symm h]
    have htrace := (BosonicLearn.effect_trace_pairing _ (ContinuousLinearMap.id ℂ _) hid Y E').2.2.2
    have he' (i : I) : (∑' j, (1 : Matrix I I ℂ) i j * Y j i) = Y i i := by
      classical
      rw [tsum_eq_single i (by intro j hj; simp [Matrix.one_apply,Ne.symm hj])]
      simp
    simp_rw [he'] at htrace
    have hnorm (k : ℕ) : inner ℂ (U (f k)) (U (f k)) = ((‖f k‖ * ‖f k‖ : ℝ) : ℂ) := by
      rw [U.inner_map_map,inner_self_eq_norm_sq_to_K,pow_two,Complex.ofReal_mul]
      rfl
    simp only [E',Function.comp_apply,ContinuousLinearMap.id_apply,hnorm] at htrace
    change (∑' i, Complex.reCLM (Y i i)) = _
    rw [← Complex.reCLM.map_tsum (diagonal_summable hY),htrace,← Complex.ofReal_tsum]
    exact ht.trans hX.2.2.2

private theorem tsum_on_product_coordinate {I A : Type} (a : A)
    (f : I × A → ℂ) (h : ∀ p, p.2 ≠ a → f p = 0) :
    (∑' p, f p) = ∑' i, f (i,a) := by
  let e : I → I × A := fun i => (i,a)
  have he : Function.Injective e := fun i j hij => congrArg Prod.fst hij
  have hs : Function.support f ⊆ Set.range e := by
    intro p hp
    by_contra hn
    exact hp (h p (fun hpa => hn ⟨p.1, Prod.ext rfl hpa.symm⟩))
  exact (he.tsum_eq hs).symm

/-- The kernel formula for conjugation commutes with retaining off-diagonal
blocks of an arbitrary spectator basis. -/
theorem tensorApply_isometricConjugation {I A : Type} [DecidableEq A]
    (M : Matrix I I ℂ) (X : Matrix (I × A) (I × A) ℂ) :
    tensorApply (isometricConjugation M) X =
      isometricConjugation (productCoeff M (1 : Matrix A A ℂ)) X := by
  classical
  ext ⟨i,a⟩ ⟨j,b⟩
  unfold tensorApply isometricConjugation matrixPairing
  have h (v : I × A) : (∑' u : I × A,
      (star (productCoeff M (1 : Matrix A A ℂ) (j,b) v) *
        productCoeff M (1 : Matrix A A ℂ) (i,a) u) * X u v) =
      ∑' k : I, (star (productCoeff M (1 : Matrix A A ℂ) (j,b) v) * M i k) * X (k,a) v := by
    rw [tsum_on_product_coordinate a]
    · simp [productCoeff]
    · intro u hu
      simp [productCoeff,Matrix.one_apply,Ne.symm hu]
  simp_rw [h]
  rw [tsum_on_product_coordinate b]
  · simp [productCoeff]
  · intro v hv
    simp [productCoeff,Matrix.one_apply,Ne.symm hv]

/-- Every isometry of the full Hilbert space acts by a trace-preserving
completely positive map on the trace-class coefficient model. -/
theorem isometricConjugation_channel {I : Type} [Countable I] (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i)) :
    IsTraceClassChannel (isometricConjugation M) := by
  classical
  refine ⟨fun X hX => isometricConjugation_traceClass M U hU hX,
    fun X Y hX hY => isometricConjugation_add M U hU hX hY,
    (fun c X _ => isometricConjugation_smul M c X),?_⟩
  intro n ρ
  have hId : ∀ (z : Hilbert (Fin n)) (i : Fin n),
      HasSum (fun j => (1 : Matrix (Fin n) (Fin n) ℂ) i j * z j) ((LinearIsometry.id : Hilbert (Fin n) →ₗᵢ[ℂ] Hilbert (Fin n)) z i) := by
    intro z i
    refine (hasSum_ite_eq i (z i)).congr_fun fun j => ?_
    by_cases h : j = i
    · subst j; simp
    · simp [Matrix.one_apply,h,Ne.symm h]
  obtain ⟨UV,hUV⟩ := product_kernel_isometry M 1 U (LinearIsometry.id) hU hId
  rw [tensorApply_isometricConjugation]
  exact isometricConjugation_density _ UV hUV ρ.density

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open scoped ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass State IsTraceClassChannel tensorApply productCoeff IsDensity)

namespace GaussRepeaterNoGo.OperatorFactor

private theorem tensorApply_channel_add {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X Y : Matrix (I × A) (I × A) ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    tensorApply T (X + Y) = tensorApply T X + tensorApply T Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  let e (c : A) (i : I) := (i,c)
  have he (c : A) : Function.Injective (e c) := fun _ _ h => congrArg Prod.fst h
  have h := hT.2.1 (X.submatrix (e a) (e b)) (Y.submatrix (e a) (e b))
    (traceClass_corner hX _ _ (he a) (he b)) (traceClass_corner hY _ _ (he a) (he b))
  exact congrFun (congrFun h i) j

theorem tensorApply_channel_smul {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) (c : ℂ) {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) :
    tensorApply T (c • X) = c • tensorApply T X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  let e (c : A) (i : I) := (i,c)
  have he (c : A) : Function.Injective (e c) := fun _ _ h => congrArg Prod.fst h
  exact congrFun (congrFun (hT.2.2.1 c _ (traceClass_corner hX _ _ (he a) (he b))) i) j

private theorem tensorApply_channel_sub {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X Y : Matrix (I × A) (I × A) ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    tensorApply T (X - Y) = tensorApply T X - tensorApply T Y := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ Y,
    tensorApply_channel_add hT hX (traceClass_scalar (-1) hY),tensorApply_channel_smul hT _ hY]
  simp [sub_eq_add_neg]

private theorem amplified_positive_trace {I J A : Type} [Countable J] [Countable A]
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    IsTraceClass (tensorApply T X) ∧ IsPosOp (tensorApply T X) ∧
    realTrace (tensorApply T X) = realTrace X := by
  let p := realTrace X
  rcases (realTrace_nonneg hp).eq_or_lt with hz | hpos
  · have hzero := zero_of_positive_trace_zero hX hp hz.symm
    have hz' : (tensorApply T (0 : Matrix (I × A) (I × A) ℂ)) = 0 := by
      ext i j
      change T 0 i.1 j.1 = _
      have h : T 0 = 0 := by simpa using hT.2.2.1 0 0 traceClass_zero
      rw [h]
      rfl
    rw [hzero,hz']
    exact ⟨traceClass_zero,posSemidef_finite_quad PosSemidef.zero,by simp [realTrace]⟩
  · let Z := ((p⁻¹ : ℝ) : ℂ) • X
    have hZ := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hX
    have hZd : IsDensity Z := ⟨hZ, posOp_real_smul _ (inv_nonneg.mpr hpos.le) hp, sum_reDiag hZ, by
      change realTrace Z = 1
      rw [realTrace_real_smul, inv_mul_cancel₀ hpos.ne']⟩
    have hY := traceClassChannel_map_density_countable_ancilla T hT (⟨Z,hZd⟩ : State (I × A))
    have hYZ : IsDensity (tensorApply T Z) := hY
    have he : (p : ℂ) • Z = X := by
      dsimp [Z]; rw [smul_smul, mul_inv_cancel₀ hpos.ne',one_smul]
    have he' : tensorApply T X = (p : ℂ) • tensorApply T Z := by
      rw [← tensorApply_channel_smul hT (p : ℂ) hZ,he]
    rw [he']
    exact ⟨traceClass_scalar _ hYZ.1,posOp_real_smul _ hpos.le hYZ.2.1,by
      rw [realTrace_real_smul,show realTrace (tensorApply T Z) = 1 from hYZ.2.2.2,mul_one]⟩

theorem matrixPairing_product {I A : Type}
    (E : Matrix I I ℂ) (F : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert A) (i : A), HasSum (fun j => F i j * z j) (V z i))
    {X : Matrix I I ℂ} {Y : Matrix A A ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    matrixPairing (productCoeff E F) (productCoeff X Y) =
      matrixPairing E X * matrixPairing F Y := by
  obtain ⟨hsx,htx⟩ := matrixPairing_summable E U hU hX
  obtain ⟨hsy,hty⟩ := matrixPairing_summable F V hV hY
  unfold matrixPairing
  have he (p q : I × A) : productCoeff E F p q * productCoeff X Y q p =
      (E p.1 q.1 * X q.1 p.1) * (F p.2 q.2 * Y q.2 p.2) := by unfold productCoeff; ring
  simp_rw [he, ← fun p : I × A =>
    tsum_mul_tsum_of_summable_norm (hsx p.1).norm (hsy p.2).norm]
  exact (tsum_mul_tsum_of_summable_norm htx.norm hty.norm).symm

private theorem tensorApply_product {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X : Matrix I I ℂ} (hX : IsTraceClass X) (Y : Matrix A A ℂ) :
    tensorApply T (productCoeff X Y) = productCoeff (T X) Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have he : (fun u v => X u v * Y a b : Matrix I I ℂ) = Y a b • X := by
    ext u v
    change X u v * Y a b = Y a b * X u v
    exact mul_comm _ _
  change T (fun u v => X u v * Y a b) i j = T X i j * Y a b
  rw [he,hT.2.2.1 _ _ hX]
  exact mul_comm _ _

private theorem tensorApply_channel_finset_sum {I J A B : Type}
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (s : Finset B) (M : B → Matrix (I × A) (I × A) ℂ)
    (hM : ∀ i ∈ s, IsTraceClass (M i)) :
    tensorApply T (∑ i ∈ s, M i) = ∑ i ∈ s, tensorApply T (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h : T 0 = 0 := by simpa using hT.2.2.1 0 0 traceClass_zero
    ext i j
    exact congrFun (congrFun h i.1) j.1
  | @insert i s hi ih =>
    have hrest (j : B) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      tensorApply_channel_add hT (hM i (Finset.mem_insert_self _ _)) (traceClass_sum _ _ hrest),
      ih hrest]

theorem matrixPairing_finset_sum {I B : Type} (E : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (s : Finset B) (M : B → Matrix I I ℂ) (hM : ∀ i ∈ s, IsTraceClass (M i)) :
    matrixPairing E (∑ i ∈ s, M i) = ∑ i ∈ s, matrixPairing E (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixPairing]
  | @insert i s hi ih =>
    have hrest (j : B) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      matrixPairing_add E U hU (hM i (Finset.mem_insert_self _ _)) (traceClass_sum _ _ hrest),
      ih hrest]

private theorem matrixPairing_amplified_finite {I J A : Type}
    (T : Matrix I I ℂ → Matrix J J ℂ) (hT : IsTraceClassChannel T)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert J →ₗᵢ[ℂ] Hilbert J)
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (VW : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert J) (i : J), HasSum (fun j => F i j * z j) (V z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i))
    (hUW : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i))
    (hVW : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => productCoeff F G i j * z j) (VW z i))
    (c : ℂ) (h : ∀ Z, IsTraceClass Z → matrixPairing F (T Z) = c * matrixPairing E Z)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (s : Finset A)
    (hXsupport : ∀ i j : I × A, i.2 ∉ s ∨ j.2 ∉ s → X i j = 0) :
    matrixPairing (productCoeff F G) (tensorApply T X) = c * matrixPairing (productCoeff E G) X := by
  classical
  let B (a b : A) := X.submatrix (fun u => (u,a)) (fun v => (v,b))
  let M (a b : A) := productCoeff (B a b) (Matrix.single a b 1)
  let N (a b : A) := productCoeff (T (B a b)) (Matrix.single a b 1)
  have hB (a b : A) : IsTraceClass (B a b) :=
    traceClass_corner hX _ _ (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)
  have hM (a b : A) : IsTraceClass (M a b) := traceClass_tensor (hB a b) (traceClass_single a b 1)
  have hN (a b : A) : IsTraceClass (N a b) := traceClass_tensor (hT.1 _ (hB a b)) (traceClass_single a b 1)
  have hXrep : X = ∑ a ∈ s, ∑ b ∈ s, M a b := by
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [Matrix.sum_apply, M, productCoeff, Matrix.single_apply]
    have he (a : A) : (∑ b ∈ s, B a b i j * (if a = p ∧ b = q then (1 : ℂ) else 0)) =
        if a = p ∧ q ∈ s then B a q i j else 0 := by
      by_cases hq : q ∈ s <;> by_cases ha : a = p <;>
      simp [hq,ha,Finset.sum_ite_eq']
    simp_rw [he]
    by_cases hp : p ∈ s <;> by_cases hq : q ∈ s
    · simp [hp,hq,Finset.sum_ite_eq',B]
    · simp [hq,hXsupport (i,p) (j,q) (Or.inr hq)]
    · simp [hp,hq,Finset.sum_ite_eq',hXsupport (i,p) (j,q) (Or.inl hp)]
    · simp [hq,hXsupport (i,p) (j,q) (Or.inl hp)]
  have hYrep : tensorApply T X = ∑ a ∈ s, ∑ b ∈ s, N a b := by
    rw [hXrep,tensorApply_channel_finset_sum hT s _ (fun a _ => traceClass_sum _ _ fun b _ => hM a b)]
    exact Finset.sum_congr rfl fun a _ => by
      rw [tensorApply_channel_finset_sum hT s _ (fun b _ => hM a b)]
      exact Finset.sum_congr rfl fun b _ => tensorApply_product hT (hB a b) _
  rw [hYrep, matrixPairing_finset_sum _ VW hVW s _ (fun a _ => traceClass_sum _ _ (fun b _ => hN a b))]
  conv_rhs =>
    rw [hXrep, matrixPairing_finset_sum _ UW hUW s _ (fun a _ => traceClass_sum _ _ (fun b _ => hM a b))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matrixPairing_finset_sum _ VW hVW s _ (fun b _ => hN a b),
    matrixPairing_finset_sum _ UW hUW s _ (fun b _ => hM a b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show N a b = productCoeff (T (B a b)) (Matrix.single a b 1) from rfl,
    show M a b = productCoeff (B a b) (Matrix.single a b 1) from rfl,
    matrixPairing_product _ _ V W hV hW (hT.1 _ (hB a b)) (traceClass_single a b 1),
    matrixPairing_product _ _ U W hU hW (hB a b) (traceClass_single a b 1),h _ (hB a b),mul_assoc]

/-- A bounded isometric test identity for a channel survives tensoring with the
identity on a countable reference and evaluating on an arbitrary joint state. -/
theorem matrixPairing_amplified_channel {I J A : Type} [Countable I] [Countable J] [Countable A]
    (T : Matrix I I ℂ → Matrix J J ℂ) (hT : IsTraceClassChannel T)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert J →ₗᵢ[ℂ] Hilbert J)
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (VW : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert J) (i : J), HasSum (fun j => F i j * z j) (V z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i))
    (hUW : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i))
    (hVW : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => productCoeff F G i j * z j) (VW z i))
    (c : ℂ) (h : ∀ Z, IsTraceClass Z → matrixPairing F (T Z) = c * matrixPairing E Z)
    (ρ : State (I × A)) :
    matrixPairing (productCoeff F G) (tensorApply T ρ.coefficients) =
      c * matrixPairing (productCoeff E G) ρ.coefficients := by
  classical
  let X := ρ.coefficients
  let ϕ := matrixPairing (productCoeff E G)
  let ψ := matrixPairing (productCoeff F G)
  let Φ : Matrix (I × A) (I × A) ℂ → Matrix (J × A) (J × A) ℂ := tensorApply T
  change ψ (Φ X) = c * ϕ X
  by_contra hn
  let r := ‖ψ (Φ X) - c * ϕ X‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let ε := r / (‖c‖ + 1)
  have hε : 0 < ε := div_pos hr (by positivity)
  obtain ⟨s,D,H,hD,hH,hDp,hHp,hrep,ht⟩ := density_finite_corner_positive_error ρ.density ε hε
  let B := finiteFockCorner s X
  have hB : IsTraceClass B := traceClass_finiteFockCorner s ρ.density.1
  have hBp : IsPosOp B := positive_finiteFockCorner s ρ.density.2.1
  have hY := amplified_positive_trace hT hB hBp
  have hTD := amplified_positive_trace hT hD hDp
  have hTH := amplified_positive_trace hT hH hHp
  have hc : ψ (Φ B) = c * ϕ B := by
    refine matrixPairing_amplified_finite T hT E F G U V W UW VW hU hV hW hUW hVW c h hB (s.image Prod.snd) ?_
    intro i j hij
    change finiteFockCorner s X i j = 0
    rw [finiteFockCorner_apply,if_neg]
    exact fun ⟨hi,hj⟩ => hij.elim (fun H => H (Finset.mem_image_of_mem Prod.snd hi))
      (fun H => H (Finset.mem_image_of_mem Prod.snd hj))
  have hdiff : IsTraceClass (D-H) := traceClass_add hD (by simpa using traceClass_scalar (-1) hH)
  have htdiff : IsTraceClass (Φ D - Φ H) := traceClass_add hTD.1 (by simpa using traceClass_scalar (-1) hTH.1)
  have hx : ϕ X = ϕ B + (ϕ D - ϕ H) := by
    change X = B + (D-H) at hrep
    rw [hrep]
    exact (matrixPairing_add _ UW hUW hB hdiff).trans
      (congrArg (ϕ B + ·) (matrixPairing_sub _ UW hUW hD hH))
  have hy : ψ (Φ X) = ψ (Φ B) + (ψ (Φ D) - ψ (Φ H)) := by
    have hre : Φ X = Φ B + (Φ D - Φ H) := by
      change X = B + (D-H) at hrep
      simpa only [Φ,tensorApply_channel_add hT hB hdiff,tensorApply_channel_sub hT hD hH] using congrArg Φ hrep
    rw [hre]
    exact (matrixPairing_add _ VW hVW hY.1 htdiff).trans
      (congrArg (ψ (Φ B) + ·) (matrixPairing_sub _ VW hVW hTD.1 hTH.1))
  have hϕ : ‖ϕ D - ϕ H‖ ≤ realTrace D + realTrace H :=
    (norm_sub_le _ _).trans (add_le_add (matrixPairing_positive_norm_le _ UW hUW hD hDp)
      (matrixPairing_positive_norm_le _ UW hUW hH hHp))
  have hψ : ‖ψ (Φ D) - ψ (Φ H)‖ ≤ realTrace D + realTrace H := by
    rw [← hTD.2.2,← hTH.2.2]
    exact (norm_sub_le _ _).trans (add_le_add (matrixPairing_positive_norm_le _ VW hVW hTD.1 hTD.2.1)
      (matrixPairing_positive_norm_le _ VW hVW hTH.1 hTH.2.1))
  have heq : ψ (Φ X) - c * ϕ X = (ψ (Φ D) - ψ (Φ H)) - c * (ϕ D - ϕ H) := by
    rw [hx,hy,hc]
    ring
  have cmp : r ≤ (‖c‖ + 1) * (realTrace D + realTrace H) := calc
    r = ‖(ψ (Φ D) - ψ (Φ H)) - c * (ϕ D - ϕ H)‖ := congrArg norm heq
    _ ≤ ‖ψ (Φ D) - ψ (Φ H)‖ + ‖c‖ * ‖ϕ D - ϕ H‖ := by simpa [norm_mul] using norm_sub_le (ψ (Φ D) - ψ (Φ H)) (c * (ϕ D - ϕ H))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hϕ (norm_nonneg c)]
  have hlt := (lt_div_iff₀ (show 0 < ‖c‖ + 1 by positivity)).mp ht
  rw [mul_comm] at hlt
  exact (not_lt_of_ge cmp) hlt

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsDensity State tensorApply productCoeff)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.OperatorFactor

structure WeylKernelAction (I : Type) [Fintype I] where
  apply : (I × Fin 2 → ℝ) → Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I)
  row : ∀ (ξ : I × Fin 2 → ℝ) (z : Hilbert (Occupation I)) (i : Occupation I),
    HasSum (fun j => oscillatorWeylKernel ξ i j * z j) (apply ξ z i)
  conjugate : ∀ (ξ : I × Fin 2 → ℝ) (i j : Occupation I),
    star (oscillatorWeylKernel (-ξ) i j) = oscillatorWeylKernel ξ j i
  inverse : ∀ (ξ : I × Fin 2 → ℝ) (z : Hilbert (Occupation I)), apply ξ (apply (-ξ) z) = z

open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)

private noncomputable def oscillatorAmp {I : Type} (ξ : I × Fin 2 → ℝ) (i : I) : ℂ :=
  (-(ξ (i,1) : ℂ) + Complex.I * (ξ (i,0) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- Displacement matrix multiplication and the vacuum identity supply the
Weyl action used for the characteristic pairing of arbitrary kernels. -/
theorem nonempty_weyl_kernel_action {I : Type} [Fintype I]
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) *
          displacementMatrix (a j + b j) (u j) (v j))) :
    Nonempty (WeylKernelAction I) := by
  classical
  obtain ⟨W,hW,hW0,hWW⟩ := product_displacement_weyl_action_core hStar hZero hMul
  have hneg (ξ : I × Fin 2 → ℝ) : oscillatorAmp (-ξ) = - oscillatorAmp ξ := by
    ext i
    simp only [oscillatorAmp, Pi.neg_apply, Complex.ofReal_neg, neg_neg]
    ring
  refine ⟨⟨fun ξ => W (oscillatorAmp ξ),fun ξ => hW (oscillatorAmp ξ),?_,?_⟩⟩
  · intro ξ i j
    change star (productDisplacement (oscillatorAmp (-ξ)) i j) = productDisplacement (oscillatorAmp ξ) j i
    rw [hneg]
    unfold productDisplacement
    simp only [star_prod,Pi.neg_apply,hStar,star_star]
  · intro ξ z
    rw [hneg,hWW (oscillatorAmp ξ) (-oscillatorAmp ξ) z,add_neg_cancel,hW0]
    have hp : displacementPhase (oscillatorAmp ξ) (-oscillatorAmp ξ) = 1 := by
      unfold displacementPhase
      apply Finset.prod_eq_one
      intro j _
      rw [Pi.neg_apply,star_neg]
      convert Complex.exp_zero using 2
      ring
    simp [hp]

theorem oscillator_pairing_eq {I : Type} [Fintype I] (W : WeylKernelAction I)
    (ξ : I × Fin 2 → ℝ) {X : OscillatorKernel I} (hX : IsTraceClass X) :
    oscillatorCharacteristic X ξ = matrixPairing (oscillatorWeylKernel ξ) X :=
  matrixPairing_reverse _ _ (W.apply ξ) (W.apply (-ξ)) (W.row ξ) (W.row (-ξ))
    (W.conjugate ξ) (W.inverse ξ) hX

def disjointPhase {I A : Type} (ξ : I × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) :
    (I ⊕ A) × Fin 2 → ℝ :=
  fun p => Sum.elim (fun i => ξ (i,p.2)) (fun a => η (a,p.2)) p.1

theorem oscillator_pairing_disjoint {I A : Type} [Fintype I] [Fintype A]
    (ξ : I × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) (X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ) :
    matrixPairing (productCoeff (oscillatorWeylKernel ξ) (oscillatorWeylKernel η)) X =
    matrixPairing (oscillatorWeylKernel (disjointPhase ξ η))
      (X.submatrix (Equiv.sumArrowEquivProdArrow I A ℕ) (Equiv.sumArrowEquivProdArrow I A ℕ)) := by
  let e : Occupation (I ⊕ A) ≃ Occupation I × Occupation A := Equiv.sumArrowEquivProdArrow I A ℕ
  have h (u v : Occupation (I ⊕ A)) : oscillatorWeylKernel (disjointPhase ξ η) u v =
      productCoeff (oscillatorWeylKernel ξ) (oscillatorWeylKernel η) (e u) (e v) := by
    unfold oscillatorWeylKernel
    rw [Fintype.prod_sum_type]
    rfl
  unfold matrixPairing
  simp_rw [h, Matrix.submatrix_apply]
  let Q := productCoeff (oscillatorWeylKernel ξ) (oscillatorWeylKernel η)
  change (∑' p, ∑' q, Q p q * X q p) =
    ∑' u : Occupation (I ⊕ A), ∑' v : Occupation (I ⊕ A), Q (e u) (e v) * X (e v) (e u)
  calc
    _ = ∑' u : Occupation (I ⊕ A), ∑' q, Q (e u) q * X q (e u) :=
      (e.tsum_eq (fun p => ∑' q, Q p q * X q p)).symm
    _ = _ := tsum_congr (fun u => (e.tsum_eq (fun q => Q (e u) q * X q (e u))).symm)


/-- The Weyl characteristic law of a Gaussian channel extends to arbitrary joint
Fock densities with a reference on which the channel acts trivially. -/
theorem gaussian_characteristic_with_reference {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    (WI : WeylKernelAction I) (WJ : WeylKernelAction J) (WA : WeylKernelAction A)
    (WIA : WeylKernelAction (I ⊕ A)) (WJA : WeylKernelAction (J ⊕ A))
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (B : Matrix (J × Fin 2) (J × Fin 2) ℝ)
    (d : J × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel J)
    (hT : IsGaussianChannel L B d T) (ρ : State (Occupation I × Occupation A))
    (ξ : J × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) :
    let eI := Equiv.sumArrowEquivProdArrow I A ℕ
    let eJ := Equiv.sumArrowEquivProdArrow J A ℕ
    oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix eJ eJ) (disjointPhase ξ η) =
      oscillatorCharacteristic (ρ.coefficients.submatrix eI eI) (disjointPhase (L.transpose *ᵥ ξ) η) *
      Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ B.mulVec ξ : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)) := by
  dsimp only
  let eI := Equiv.sumArrowEquivProdArrow I A ℕ
  let eJ := Equiv.sumArrowEquivProdArrow J A ℕ
  let υ := L.transpose *ᵥ ξ
  let c := Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ B.mulVec ξ : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))
  let X := ρ.coefficients
  let Y := tensorApply T X
  have hY := traceClassChannel_map_density_countable_ancilla T hT.1 ρ
  have hX' : IsTraceClass (X.submatrix eI eI) := traceClass_corner ρ.density.1 _ _ eI.injective eI.injective
  have hY' : IsTraceClass (Y.submatrix eJ eJ) := traceClass_corner hY.1 _ _ eJ.injective eJ.injective
  change oscillatorCharacteristic (Y.submatrix eJ eJ) (disjointPhase ξ η) =
    oscillatorCharacteristic (X.submatrix eI eI) (disjointPhase υ η) * c
  rw [oscillator_pairing_eq WJA _ hY', oscillator_pairing_eq WIA _ hX',
    ← oscillator_pairing_disjoint ξ η Y, ← oscillator_pairing_disjoint υ η X,mul_comm _ c]
  obtain ⟨U,hU⟩ := product_kernel_isometry _ _ (WI.apply υ) (WA.apply η) (WI.row υ) (WA.row η)
  obtain ⟨V,hV⟩ := product_kernel_isometry _ _ (WJ.apply ξ) (WA.apply η) (WJ.row ξ) (WA.row η)
  refine matrixPairing_amplified_channel T hT.1 _ _ _ _ _ _ U V
    (WI.row υ) (WJ.row ξ) (WA.row η) hU hV c (fun Z hZ => ?_) ρ
  rw [← oscillator_pairing_eq WJ _ (hT.1.1 Z hZ), ← oscillator_pairing_eq WI _ hZ, hT.2 Z hZ ξ, mul_comm]

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion IsTraceClass)

namespace GaussRepeaterNoGo.OperatorFactor

/-- An isometric implementation of the Weyl intertwining relation gives
the Gaussian channel on every trace-class kernel. -/
theorem gaussian_channel_of_weyl_intertwining {I : Type} [Fintype I]
    (W : WeylKernelAction I) (M : Matrix (Occupation I) (Occupation I) ℂ)
    (U : Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I))
    (hU : ∀ x i, HasSum (fun j => M i j * x j) (U x i))
    (L : Matrix (I × Fin 2) (I × Fin 2) ℝ) (d : I × Fin 2 → ℝ)
    (hW : ∀ ξ x, W.apply ξ (U x) =
      Complex.exp (Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)) • U (W.apply (L.transpose *ᵥ ξ) x)) :
    IsGaussianChannel L 0 d (isometricConjugation M) := by
  have hChan := isometricConjugation_channel M U hU
  refine ⟨hChan,fun X hX ξ => ?_⟩
  obtain ⟨E⟩ := hX
  let Y := isometricConjugation M X
  let R : NuclearExpansion Y := ⟨U ∘ E.left,U ∘ E.right,
    by simpa using E.summable,isometricConjugation_expansion M U hU E⟩
  let υ := L.transpose *ᵥ ξ
  let c := Complex.exp (Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))
  have hY : IsTraceClass Y := ⟨R⟩
  change oscillatorCharacteristic Y ξ = oscillatorCharacteristic X υ * _
  rw [oscillator_pairing_eq W ξ hY,oscillator_pairing_eq W υ ⟨E⟩]
  have hOutput := (BosonicLearn.effect_trace_pairing _ (W.apply ξ).toContinuousLinearMap (W.row ξ) Y R).2.2.2
  have hInput := (BosonicLearn.effect_trace_pairing _ (W.apply υ).toContinuousLinearMap (W.row υ) X E).2.2.2
  rw [show matrixPairing (oscillatorWeylKernel ξ) Y =
      ∑' k, inner ℂ (U (E.right k)) (W.apply ξ (U (E.left k))) from hOutput,
    show matrixPairing (oscillatorWeylKernel υ) X =
      ∑' k, inner ℂ (E.right k) (W.apply υ (E.left k)) from hInput]
  have he (k : ℕ) :
      inner ℂ (U (E.right k)) (W.apply ξ (U (E.left k))) =
        c * inner ℂ (E.right k) (W.apply υ (E.left k)) := by
    rw [hW,inner_smul_right,U.inner_map_map]
  simp_rw [he,tsum_mul_left]
  simp [c, mul_comm]

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsDensity State tensorApply productCoeff)

namespace GaussRepeaterNoGo.OperatorFactor

theorem ae_tensorApply_instr_add {Ω I J A : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X Y : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    ∀ᵐ x, tensorApply (T x) (X + Y) = tensorApply (T x) X + tensorApply (T x) Y := by
  let e (a : A) (i : I) := (i,a)
  have he (a : A) : Function.Injective (e a) := fun _ _ h => congrArg Prod.fst h
  have h (a b : A) :=
    hT.map_add (X.submatrix (e a) (e b)) (Y.submatrix (e a) (e b))
      (traceClass_corner hX _ _ (he a) (he b)) (traceClass_corner hY _ _ (he a) (he b))
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (h a))] with x hx
  ext ⟨i,a⟩ ⟨j,b⟩
  exact congrFun (congrFun (hx a b) i) j

theorem ae_tensorApply_instr_smul {Ω I J A : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (c : ℂ) {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) :
    ∀ᵐ x, tensorApply (T x) (c • X) = c • tensorApply (T x) X := by
  let e (a : A) (i : I) := (i,a)
  have he (a : A) : Function.Injective (e a) := fun _ _ h => congrArg Prod.fst h
  have h (a b : A) := hT.map_smul c _ (traceClass_corner hX _ _ (he a) (he b))
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (h a))] with x hx
  ext ⟨i,a⟩ ⟨j,b⟩
  exact congrFun (congrFun (hx a b) i) j

private theorem ae_tensorApply_instr_sub {Ω I J A : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X Y : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    ∀ᵐ x, tensorApply (T x) (X - Y) = tensorApply (T x) X - tensorApply (T x) Y := by
  filter_upwards [ae_tensorApply_instr_add hT hX (traceClass_scalar (-1) hY),
    ae_tensorApply_instr_smul hT (-1) hY] with x hh hys
  rw [sub_eq_add_neg,← neg_one_smul ℂ Y,hh,hys]
  simp [sub_eq_add_neg]

theorem ae_tensorApply_instr_zero {Ω I J A : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) :
    ∀ᵐ x, tensorApply (T x) (0 : Matrix (I × A) (I × A) ℂ) = 0 := by
  filter_upwards [hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero] with x hx
  have he : T x 0 = 0 := by simpa using hx
  ext i j
  exact congrFun (congrFun he i.1) j.1

private theorem amplified_entry_measurable {Ω I J A : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (p q : J × A) :
    Measurable (fun x => tensorApply (T x) X p q) :=
  hT.measurable _ (traceClass_corner hX (fun i => (i,p.2)) (fun j => (j,q.2))
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)) p.1 q.1

/-- An amplified instrument preserves the integrated trace of a positive
trace-class input, including inputs of arbitrary finite trace. -/
theorem amplified_instrument_positive_trace {Ω I J A : Type} [MeasureSpace Ω] [Countable J] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    (∀ᵐ x, IsTraceClass (tensorApply (T x) X) ∧ IsPosOp (tensorApply (T x) X)) ∧
      Integrable (fun x => realTrace (tensorApply (T x) X)) ∧
      (∫ x, realTrace (tensorApply (T x) X)) = realTrace X := by
  let Φ (x : Ω) := tensorApply (T x) (A := A)
  let p := realTrace X
  rcases (realTrace_nonneg hp).eq_or_lt with hz | hpos
  · have hzero := zero_of_positive_trace_zero hX hp hz.symm
    have ht : (fun x => realTrace (Φ x X)) =ᵐ[volume] (fun _ : Ω => 0) := by
      filter_upwards [ae_tensorApply_instr_zero (A := A) hT] with x hx
      change Φ x 0 = 0 at hx
      simp [hzero,hx,realTrace]
    refine ⟨?_,(integrable_zero Ω ℝ volume).congr ht.symm,?_⟩
    · filter_upwards [ae_tensorApply_instr_zero (A := A) hT] with x hx
      change IsTraceClass (Φ x X) ∧ IsPosOp (Φ x X)
      change Φ x 0 = 0 at hx
      rw [hzero,hx]
      exact ⟨traceClass_zero,posSemidef_finite_quad PosSemidef.zero⟩
    · change (∫ x, realTrace (Φ x X)) = realTrace X
      rw [integral_congr_ae ht,integral_zero,← hz]
  · let Z := ((p⁻¹ : ℝ) : ℂ) • X
    have hZ := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hX
    have hZd : IsDensity Z := ⟨hZ,posOp_real_smul _ (inv_nonneg.mpr hpos.le) hp,sum_reDiag hZ,by
      change realTrace Z = 1
      rw [realTrace_real_smul,inv_mul_cancel₀ hpos.ne']⟩
    have hrep : (p : ℂ) • Z = X := by
      dsimp [Z]; rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    have hsc : ∀ᵐ x, Φ x X = (p : ℂ) • Φ x Z := by
      filter_upwards [ae_tensorApply_instr_smul hT (p : ℂ) hZ] with x hx
      change Φ x ((p : ℂ) • Z) = _ at hx
      rwa [hrep] at hx
    obtain ⟨hY,hTz⟩ := instrument_on_density_countable_ancilla hT (⟨Z,hZd⟩ : State (I × A))
    have hY' : ∀ᵐ x, IsTraceClass (Φ x Z) ∧ IsPosOp (Φ x Z) := hY
    have hzmeas : Measurable (fun x => realTrace (Φ x Z)) :=
      Measurable.tsum fun k => Complex.continuous_re.measurable.comp (amplified_entry_measurable hT hZ k k)
    have hzp : 0 ≤ᵐ[volume] fun x => realTrace (Φ x Z) :=
      hY'.mono fun x hx => realTrace_nonneg hx.2
    have hzi : Integrable (fun x => realTrace (Φ x Z)) := by
      refine ⟨hzmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hzp).mpr ?_⟩
      change (∫⁻ x, ENNReal.ofReal (realTrace (Φ x Z))) = 1 at hTz
      rw [hTz]
      exact ENNReal.one_lt_top
    have hzt : (∫ x, realTrace (Φ x Z)) = 1 :=
      ENNReal.ofReal_eq_one.mp ((ofReal_integral_eq_lintegral_ofReal hzi hzp).trans hTz)
    have ht : (fun x => realTrace (Φ x X)) =ᵐ[volume] (fun x => p * realTrace (Φ x Z)) := by
      filter_upwards [hsc] with x hx
      rw [hx,realTrace_real_smul]
    refine ⟨?_,(hzi.const_mul p).congr ht.symm,?_⟩
    · filter_upwards [hsc,hY'] with x hx hy
      change IsTraceClass (Φ x X) ∧ IsPosOp (Φ x X)
      rw [hx]
      exact ⟨traceClass_scalar _ hy.1,posOp_real_smul _ hpos.le hy.2⟩
    · change (∫ x, realTrace (Φ x X)) = p
      rw [integral_congr_ae ht,integral_const_mul,hzt,mul_one]

/-- A bounded output test of a positive amplified instrument input is
integrable, with the original input trace as an integral-norm bound. -/
theorem amplified_instrument_test_bound {Ω I J A : Type} [MeasureSpace Ω] [Countable J] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (F : Matrix (J × A) (J × A) ℂ) (V : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hV : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => F i j * z j) (V z i))
    (ω : Ω → ℂ) (hm : Measurable ω) (hw : ∀ᵐ x, ‖ω x‖ ≤ 1)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    Integrable (fun x => ω x * matrixPairing F (tensorApply (T x) X)) ∧
      ‖∫ x, ω x * matrixPairing F (tensorApply (T x) X)‖ ≤ realTrace X := by
  obtain ⟨hTC,hInt,hMean⟩ := amplified_instrument_positive_trace hT hX hp
  have hmeas : Measurable (fun x => matrixPairing F (tensorApply (T x) X)) :=
    Measurable.tsum fun i => Measurable.tsum fun j => measurable_const.mul (amplified_entry_measurable hT hX j i)
  have hle : ∀ᵐ x, ‖ω x * matrixPairing F (tensorApply (T x) X)‖ ≤ realTrace (tensorApply (T x) X) := by
    filter_upwards [hTC,hw] with x hx hω
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hω (norm_nonneg _)).trans
      (by simpa only [one_mul] using matrixPairing_positive_norm_le F V hV hx.1 hx.2)
  exact ⟨hInt.mono' (hm.mul hmeas).aestronglyMeasurable hle,
    (norm_integral_le_of_norm_le hInt hle).trans_eq hMean⟩

/-- An identity for the weighted instrument characteristic tests on finite
corners extends to all joint input densities by positive trace approximation. -/
theorem instrument_test_identity_of_finite_corners {Ω I J A : Type}
    [MeasureSpace Ω] [Countable I] [Countable J] [Countable A] [DecidableEq (I × A)]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (E : Matrix (I × A) (I × A) ℂ) (U : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (hU : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => E i j * z j) (U z i))
    (F : Matrix (J × A) (J × A) ℂ) (V : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hV : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => F i j * z j) (V z i))
    (ω : Ω → ℂ) (hm : Measurable ω) (hw : ∀ᵐ x, ‖ω x‖ ≤ 1) (c : ℂ)
    (ρ : State (I × A))
    (hFinite : ∀ s : Finset (I × A),
      (∫ x, ω x * matrixPairing F (tensorApply (T x) (finiteFockCorner s ρ.coefficients))) =
        c * matrixPairing E (finiteFockCorner s ρ.coefficients)) :
    Integrable (fun x => ω x * matrixPairing F (tensorApply (T x) ρ.coefficients)) ∧
      (∫ x, ω x * matrixPairing F (tensorApply (T x) ρ.coefficients)) = c * matrixPairing E ρ.coefficients := by
  let X := ρ.coefficients
  let ψ (M : Matrix (I × A) (I × A) ℂ) (x : Ω) := ω x * matrixPairing F (tensorApply (T x) M)
  let φ := matrixPairing E
  have hX := ρ.density
  change Integrable (ψ X) ∧ (∫ x, ψ X x) = c * φ X
  refine ⟨(amplified_instrument_test_bound hT F V hV ω hm hw hX.1 hX.2.1).1,?_⟩
  by_contra hn
  let r := ‖(∫ x, ψ X x) - c * φ X‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let ε := r / (‖c‖ + 1)
  have hε : 0 < ε := div_pos hr (by positivity)
  obtain ⟨s,P,Q,hP,hQ,hPp,hQp,he,ht⟩ := density_finite_corner_positive_error hX ε hε
  let B := finiteFockCorner s X
  have hB := traceClass_finiteFockCorner s hX.1
  have hBp := positive_finiteFockCorner s hX.2.1
  have hDiff : IsTraceClass (P-Q) := traceClass_add hP (by simpa using traceClass_scalar (-1) hQ)
  obtain ⟨hTB,_,_⟩ := amplified_instrument_positive_trace hT hB hBp
  obtain ⟨hTP,_,_⟩ := amplified_instrument_positive_trace hT hP hPp
  obtain ⟨hTQ,_,_⟩ := amplified_instrument_positive_trace hT hQ hQp
  have hΨ : ψ X =ᵐ[volume] fun x => ψ B x + (ψ P x - ψ Q x) := by
    filter_upwards [ae_tensorApply_instr_add hT hB hDiff, ae_tensorApply_instr_sub hT hP hQ,
      hTB,hTP,hTQ] with x hAdd hSub hB' hP' hQ'
    have hdiff' : IsTraceClass (tensorApply (T x) P - tensorApply (T x) Q) :=
      traceClass_add hP'.1 (by simpa using traceClass_scalar (-1) hQ'.1)
    have hX' : tensorApply (T x) X = tensorApply (T x) B +
        (tensorApply (T x) P - tensorApply (T x) Q) := by
      exact (congrArg (tensorApply (T x)) he).trans (hAdd.trans (congrArg (tensorApply (T x) B + ·) hSub))
    have hBtc : IsTraceClass (tensorApply (T x) B) := hB'.1
    change ω x * matrixPairing F (tensorApply (T x) X) =
      ω x * matrixPairing F (tensorApply (T x) B) +
        (ω x * matrixPairing F (tensorApply (T x) P) - ω x * matrixPairing F (tensorApply (T x) Q))
    rw [hX',matrixPairing_add _ V hV hBtc hdiff',matrixPairing_sub _ V hV hP'.1 hQ'.1,mul_add,mul_sub]
  have hφ : φ X = φ B + (φ P - φ Q) := by
    exact (congrArg φ he).trans ((matrixPairing_add _ U hU hB hDiff).trans
      (congrArg (φ B + ·) (matrixPairing_sub _ U hU hP hQ)))
  obtain ⟨hIB,_⟩ := amplified_instrument_test_bound hT F V hV ω hm hw hB hBp
  obtain ⟨hIP,hNP⟩ := amplified_instrument_test_bound hT F V hV ω hm hw hP hPp
  obtain ⟨hIQ,hNQ⟩ := amplified_instrument_test_bound hT F V hV ω hm hw hQ hQp
  have hInt : (∫ x, ψ X x) = c * φ B + ((∫ x, ψ P x) - ∫ x, ψ Q x) := by
    have hiB : Integrable (ψ B) := hIB
    have hiP : Integrable (ψ P) := hIP
    have hiQ : Integrable (ψ Q) := hIQ
    calc
      _ = ∫ x, ψ B x + (ψ P - ψ Q) x := integral_congr_ae hΨ
      _ = (∫ x, ψ B x) + (∫ x, (ψ P - ψ Q) x) := integral_add hiB (hiP.sub hiQ)
      _ = _ := congrArg₂ (· + ·) (hFinite s) (integral_sub hiP hiQ)
  have heq : (∫ x, ψ X x) - c * φ X =
      ((∫ x, ψ P x) - ∫ x, ψ Q x) - c * (φ P - φ Q) := by
    rw [hInt,hφ]
    ring
  have hφb : ‖φ P - φ Q‖ ≤ realTrace P + realTrace Q :=
    (norm_sub_le _ _).trans (add_le_add (matrixPairing_positive_norm_le _ U hU hP hPp)
      (matrixPairing_positive_norm_le _ U hU hQ hQp))
  have hψb : ‖(∫ x, ψ P x) - ∫ x, ψ Q x‖ ≤ realTrace P + realTrace Q :=
    (norm_sub_le _ _).trans (add_le_add hNP hNQ)
  have hb : r ≤ (‖c‖ + 1) * (realTrace P + realTrace Q) := calc
    _ = ‖((∫ x, ψ P x) - ∫ x, ψ Q x) - c * (φ P - φ Q)‖ := congrArg norm heq
    _ ≤ ‖(∫ x, ψ P x) - ∫ x, ψ Q x‖ + ‖c‖ * ‖φ P - φ Q‖ := by simpa only [norm_mul] using norm_sub_le ((∫ x, ψ P x) - ∫ x, ψ Q x) (c * (φ P - φ Q))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hφb (norm_nonneg c)]
  have hlt := (lt_div_iff₀ (show 0 < ‖c‖ + 1 by positivity)).mp ht
  rw [mul_comm] at hlt
  exact (not_lt_of_ge hb) hlt


end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass tensorApply productCoeff)

namespace GaussRepeaterNoGo.OperatorFactor

private theorem ae_tensorApply_instr_sum {Ω I J A B : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (s : Finset B) (X : B → Matrix (I × A) (I × A) ℂ)
    (hX : ∀ i ∈ s, IsTraceClass (X i)) :
    ∀ᵐ x, tensorApply (T x) (∑ i ∈ s, X i) = ∑ i ∈ s, tensorApply (T x) (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using ae_tensorApply_instr_zero (A := A) hT
  | @insert i s hi ih =>
    have hr (j : B) (hj : j ∈ s) := hX j (Finset.mem_insert_of_mem hj)
    filter_upwards [ae_tensorApply_instr_add hT (hX i (Finset.mem_insert_self _ _)) (traceClass_sum _ _ hr),
      ih hr] with x hx hy
    rw [Finset.sum_insert hi,Finset.sum_insert hi,hx,hy]

private theorem ae_tensorApply_instr_product {Ω I J A : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X : Matrix I I ℂ} (hX : IsTraceClass X) (Y : Matrix A A ℂ) :
    ∀ᵐ x, tensorApply (T x) (productCoeff X Y) = productCoeff (T x X) Y := by
  have hs (a b : A) := hT.map_smul (Y a b) X hX
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (hs a))] with x hx
  ext ⟨i,a⟩ ⟨j,b⟩
  have he : (fun u v => X u v * Y a b : Matrix I I ℂ) = Y a b • X := by
    ext u v
    change X u v * Y a b = Y a b * X u v
    exact mul_comm _ _
  change T x (fun u v => X u v * Y a b) i j = T x X i j * Y a b
  rw [he,hx a b]
  exact mul_comm _ _

/-- Adding a spectator to a weighted characteristic identity for an instrument
preserves the identity on kernels with finite spectator support. -/
theorem instrument_finite_product_test {Ω I J A : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert J →ₗᵢ[ℂ] Hilbert J)
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (VW : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert J) (i : J), HasSum (fun j => F i j * z j) (V z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i))
    (hUW : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i))
    (hVW : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => productCoeff F G i j * z j) (VW z i))
    (ω : Ω → ℂ) (c : ℂ)
    (h : ∀ Z, IsTraceClass Z → Integrable (fun x => ω x * matrixPairing F (T x Z)) ∧
      (∫ x, ω x * matrixPairing F (T x Z)) = c * matrixPairing E Z)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (s : Finset A)
    (hXsupport : ∀ i j : I × A, i.2 ∉ s ∨ j.2 ∉ s → X i j = 0) :
    Integrable (fun x => ω x * matrixPairing (productCoeff F G) (tensorApply (T x) X)) ∧
      (∫ x, ω x * matrixPairing (productCoeff F G) (tensorApply (T x) X)) =
        c * matrixPairing (productCoeff E G) X := by
  classical
  let B (a b : A) := X.submatrix (fun u => (u,a)) (fun v => (v,b))
  let M (a b : A) := productCoeff (B a b) (Matrix.single a b 1)
  let N (x : Ω) (a b : A) := productCoeff (T x (B a b)) (Matrix.single a b 1)
  let m (a b : A) := matrixPairing G (Matrix.single a b 1)
  let f (a b : A) (x : Ω) := (ω x * matrixPairing F (T x (B a b))) * m a b
  have hB (a b : A) : IsTraceClass (B a b) :=
    traceClass_corner hX _ _ (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)
  have hM (a b : A) : IsTraceClass (M a b) := traceClass_tensor (hB a b) (traceClass_single a b 1)
  have hN (a b : A) : ∀ᵐ x, IsTraceClass (T x (B a b)) := hT.traceClass _ (hB a b)
  have hEq : X = ∑ a ∈ s, ∑ b ∈ s, M a b := by
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [Matrix.sum_apply,M,productCoeff,Matrix.single_apply]
    have he (a : A) : (∑ b ∈ s, B a b i j * (if a = p ∧ b = q then (1 : ℂ) else 0)) =
        if a = p ∧ q ∈ s then B a q i j else 0 := by
      by_cases hq : q ∈ s <;> by_cases ha : a = p <;> simp [hq,ha,Finset.sum_ite_eq']
    simp_rw [he]
    by_cases hp : p ∈ s <;> by_cases hq : q ∈ s
    · simp [hp,hq,Finset.sum_ite_eq',B]
    · simp [hq,hXsupport (i,p) (j,q) (Or.inr hq)]
    · simp [hp,hq,Finset.sum_ite_eq',hXsupport (i,p) (j,q) (Or.inl hp)]
    · simp [hq,hXsupport (i,p) (j,q) (Or.inl hp)]
  have hY : ∀ᵐ x, tensorApply (T x) X = ∑ a ∈ s, ∑ b ∈ s, N x a b := by
    have hrows (a : A) := ae_tensorApply_instr_sum hT s (M a) (fun b _ => hM a b)
    have hcols (a b : A) := ae_tensorApply_instr_product hT (hB a b) (Matrix.single a b 1)
    filter_upwards [ae_tensorApply_instr_sum hT s (fun a => ∑ b ∈ s, M a b)
        (fun a _ => traceClass_sum _ _ (fun b _ => hM a b)),
      ae_all_iff.mpr hrows, ae_all_iff.mpr fun a => ae_all_iff.mpr (hcols a)] with x hx hr hc
    rw [hEq,hx]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hr a]
    exact Finset.sum_congr rfl fun b _ => hc a b
  have hCoeff : (fun x => ω x * matrixPairing (productCoeff F G) (tensorApply (T x) X)) =ᵐ[volume]
      fun x => ∑ a ∈ s, ∑ b ∈ s, f a b x := by
    filter_upwards [hY,ae_all_iff.mpr fun a => ae_all_iff.mpr (hN a)] with x hx hy
    rw [hx, matrixPairing_finset_sum _ VW hVW _ _ (fun a _ => traceClass_sum _ _
      (fun b _ => traceClass_tensor (hy a b) (traceClass_single _ _ _))),Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [matrixPairing_finset_sum _ VW hVW _ _ (fun b _ => traceClass_tensor (hy a b) (traceClass_single _ _ _)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ω x * matrixPairing (productCoeff F G)
      (productCoeff (T x (B a b)) (Matrix.single a b 1)) = _
    rw [matrixPairing_product _ _ V W hV hW (hy a b) (traceClass_single a b 1)]
    exact (mul_assoc _ _ _).symm
  have hi (a b : A) : Integrable (f a b) := (h _ (hB a b)).1.mul_const _
  have hi' (a : A) : Integrable (fun x => ∑ b ∈ s, f a b x) := integrable_finsetSum _ fun b _ => hi a b
  refine ⟨(integrable_finsetSum _ (fun a _ => hi' a)).congr hCoeff.symm,?_⟩
  rw [integral_congr_ae hCoeff,integral_finsetSum _ (fun a _ => hi' a)]
  conv_rhs =>
    rw [hEq, matrixPairing_finset_sum _ UW hUW _ _ (fun a _ => traceClass_sum _ _ (fun b _ => hM a b))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hi a b),matrixPairing_finset_sum _ UW hUW _ _ (fun b _ => hM a b),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∫ x, (ω x * matrixPairing F (T x (B a b))) * m a b) =
    c * matrixPairing (productCoeff E G) (productCoeff (B a b) (Matrix.single a b 1))
  rw [integral_mul_const,(h _ (hB a b)).2,
    matrixPairing_product _ _ U W hU hW (hB a b) (traceClass_single a b 1)]
  exact mul_assoc _ _ _

theorem instrument_product_test {Ω I J A : Type} [MeasureSpace Ω] [Countable I] [Countable J] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert J →ₗᵢ[ℂ] Hilbert J)
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (VW : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert J) (i : J), HasSum (fun j => F i j * z j) (V z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i))
    (hUW : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i))
    (hVW : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => productCoeff F G i j * z j) (VW z i))
    (ω : Ω → ℂ) (hm : Measurable ω) (hw : ∀ᵐ x, ‖ω x‖ ≤ 1) (c : ℂ)
    (h : ∀ Z, IsTraceClass Z → Integrable (fun x => ω x * matrixPairing F (T x Z)) ∧
      (∫ x, ω x * matrixPairing F (T x Z)) = c * matrixPairing E Z)
    (ρ : QAlgorithms.Papers.Independent.Dependency50.P33.State (I × A)) :
    Integrable (fun x => ω x * matrixPairing (productCoeff F G) (tensorApply (T x) ρ.coefficients)) ∧
      (∫ x, ω x * matrixPairing (productCoeff F G) (tensorApply (T x) ρ.coefficients)) =
        c * matrixPairing (productCoeff E G) ρ.coefficients := by
  classical
  apply instrument_test_identity_of_finite_corners hT _ UW hUW _ VW hVW ω hm hw c ρ
  intro s
  refine (instrument_finite_product_test hT E F G U V W UW VW hU hV hW hUW hVW ω c h
    (traceClass_finiteFockCorner s ρ.density.1) (s.image Prod.snd) ?_).2
  intro i j hs
  rw [finiteFockCorner_apply,if_neg]
  exact fun ⟨hi,hj⟩ => hs.elim (fun H => H (Finset.mem_image_of_mem Prod.snd hi))
    (fun H => H (Finset.mem_image_of_mem Prod.snd hj))


end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass tensorApply productCoeff)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.OperatorFactor

/-- The homodyne Fourier-characteristic identity remains valid on a joint
trace-class probe with a spectator Fock system. -/
theorem homodyne_characteristic_with_reference {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    (WI : WeylKernelAction I) (WA : WeylKernelAction A) (WIA : WeylKernelAction (I ⊕ A))
    (j : I) (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I)
    (hH : IsHomodyneReset j H) (ρ : State (Occupation I × Occupation A))
    (ξ : I × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) (u : ℝ) :
    let e := Equiv.sumArrowEquivProdArrow I A ℕ
    let ξout := disjointPhase ξ η
    let ξin := disjointPhase (setModeX j u ξ) η
    let ω (x : Fin 1 → ℝ) := Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ))
    let c := Complex.exp (-(1 / 4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ))
    Integrable (fun x => ω x *
      oscillatorCharacteristic ((tensorApply (H x) ρ.coefficients).submatrix e e) ξout) ∧
      (∫ x, ω x * oscillatorCharacteristic ((tensorApply (H x) ρ.coefficients).submatrix e e) ξout) =
        oscillatorCharacteristic (ρ.coefficients.submatrix e e) ξin * c := by
  classical
  dsimp only
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  let ζ := setModeX j u ξ
  let F := oscillatorWeylKernel ξ
  let E := oscillatorWeylKernel ζ
  let G := oscillatorWeylKernel η
  let ω (x : Fin 1 → ℝ) := Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ))
  let c := Complex.exp (-(1 / 4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ))
  let X := ρ.coefficients
  let Y (x : Fin 1 → ℝ) := tensorApply (H x) X
  have hω : Measurable ω := by unfold ω; fun_prop
  have hω₀ : ∀ᵐ x, ‖ω x‖ ≤ 1 := by simp [ω,Complex.norm_exp,Complex.mul_re]
  have hBase (Z : OscillatorKernel I) (hZ : IsTraceClass Z) :
      Integrable (fun x => ω x * matrixPairing F (H x Z)) ∧
        (∫ x, ω x * matrixPairing F (H x Z)) = c * matrixPairing E Z := by
    have hh := hH.2 Z hZ ξ u
    have he : (fun x => ω x * matrixPairing F (H x Z)) =ᵐ[volume]
        fun x => ω x * oscillatorCharacteristic (H x Z) ξ := by
      filter_upwards [hH.1.traceClass Z hZ] with x hx
      exact congrArg (ω x * ·) (oscillator_pairing_eq WI ξ hx).symm
    refine ⟨hh.1.congr he.symm,?_⟩
    rw [integral_congr_ae he]
    exact hh.2.trans (by rw [oscillator_pairing_eq WI ζ hZ,mul_comm])
  obtain ⟨U,hU⟩ := product_kernel_isometry E G (WI.apply ζ) (WA.apply η) (WI.row ζ) (WA.row η)
  obtain ⟨V,hV⟩ := product_kernel_isometry F G (WI.apply ξ) (WA.apply η) (WI.row ξ) (WA.row η)
  have hi := instrument_product_test hH.1 E F G _ _ _ U V
    (WI.row ζ) (WI.row ξ) (WA.row η) hU hV ω hω hω₀ c hBase ρ
  have hInput : IsTraceClass (X.submatrix e e) :=
    traceClass_corner ρ.density.1 _ _ e.injective e.injective
  have hOutput := (instrument_on_density_countable_ancilla hH.1 ρ).1
  have hY : (fun x => ω x * oscillatorCharacteristic ((Y x).submatrix e e) (disjointPhase ξ η)) =ᵐ[volume]
      fun x => ω x * matrixPairing (productCoeff F G) (Y x) := by
    filter_upwards [hOutput] with x hx
    have hYtr : IsTraceClass ((Y x).submatrix e e) := traceClass_corner hx.1 _ _ e.injective e.injective
    exact congrArg (ω x * ·) ((oscillator_pairing_eq WIA _ hYtr).trans
      (oscillator_pairing_disjoint ξ η (Y x)).symm)
  change Integrable (fun x => ω x * oscillatorCharacteristic ((Y x).submatrix e e) (disjointPhase ξ η)) ∧
    (∫ x, ω x * oscillatorCharacteristic ((Y x).submatrix e e) (disjointPhase ξ η)) =
      oscillatorCharacteristic (X.submatrix e e) (disjointPhase ζ η) * c
  refine ⟨hi.1.congr hY.symm,?_⟩
  rw [integral_congr_ae hY]
  exact hi.2.trans (by rw [oscillator_pairing_eq WIA _ hInput,← oscillator_pairing_disjoint ζ η X,mul_comm])

end GaussRepeaterNoGo.OperatorFactor

open Matrix

namespace GaussRepeaterNoGo.OperatorFactor

private abbrev Quad (I : Type) := I × Fin 2

/-- Only the two quadratures of the detected mode are removed from a probe. -/
def eraseHomodyne {I : Type} [DecidableEq I] (j : I) (ξ : Quad I → ℝ) : Quad I → ℝ :=
  fun a => if a.1 = j then 0 else ξ a

private theorem replace_mode_eq {I : Type} [DecidableEq I] (j : I) (u : ℝ) (ξ : Quad I → ℝ) :
    (fun a : Quad I => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a) =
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
    (V : Matrix (Quad I) (Quad I) ℝ) (hV : V.transpose = V) (j : I) (u : ℝ) (ξ : Quad I → ℝ) :
    let ξu : Quad I → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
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
    (d : Quad I → ℝ) (j : I) (u : ℝ) (ξ : Quad I → ℝ) :
    let ξu : Quad I → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
    d ⬝ᵥ ξu = d ⬝ᵥ eraseHomodyne j ξ + u * d (j,0) := by
  dsimp only
  rw [replace_mode_eq, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]

/-- The Gaussian characteristic exponent for the homodyne probe separates into a scalar Fourier Gaussian and the retained-mode terms. -/
theorem homodyne_joint_gaussian_exponent {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix (Quad I) (Quad I) ℝ) (hV : V.transpose = V) (d : Quad I → ℝ)
    (j : I) (u : ℝ) (ξ : Quad I → ℝ) :
    let ξu : Quad I → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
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

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory
open scoped ENNReal

namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix

namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor


open MeasureTheory

namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor


open MeasureTheory

namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory
open Filter Set
open scoped Topology

namespace GaussRepeaterNoGo.OperatorFactor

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

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix

namespace GaussRepeaterNoGo.OperatorFactor

private abbrev ConditionalPhase (I : Type) := I × Fin 2

/-- The marginal density of a homodyne outcome at mean `z` and covariance entry `v`. -/
noncomputable def homodyneWeight (v z x : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * v))⁻¹ * Real.exp (-(x - z)^2 / v)

lemma homodyneWeight_pos {v : ℝ} (hv : 0 < v) (z x : ℝ) : 0 < homodyneWeight v z x := by
  unfold homodyneWeight
  positivity

/-- The characteristic exponent after homodyne conditioning and resetting the measured mode to vacuum. -/
noncomputable def homodyneExponent {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix (ConditionalPhase I) (ConditionalPhase I) ℝ) (d : ConditionalPhase I → ℝ) (j : I) (x : ℝ) (ξ : ConditionalPhase I → ℝ) : ℂ :=
  let k : ConditionalPhase I := (j,0)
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
    (V : Matrix (ConditionalPhase I) (ConditionalPhase I) ℝ) (hV : V.transpose = V) (d : ConditionalPhase I → ℝ)
    (j : I) (hv : 0 < V (j,0) (j,0))
    (F : (Fin 1 → ℝ) → (ConditionalPhase I → ℝ) → ℂ)
    (ξ : ConditionalPhase I → ℝ) (hF : Integrable (fun x => F x ξ))
    (h : ∀ u : ℝ,
      let ξu : ConditionalPhase I → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
      (∫ x, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * F x ξ) =
        Complex.exp (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) *
        Complex.exp (-(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ)))
    : ∀ᵐ x, F x ξ = (homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0) : ℂ) *
      Complex.exp (homodyneExponent V d j (x 0) ξ) := by
  let k : ConditionalPhase I := (j,0)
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
    (V : Matrix (ConditionalPhase I) (ConditionalPhase I) ℝ) (hV : V.transpose = V) (d : ConditionalPhase I → ℝ)
    (j : I) (hv : 0 < V (j,0) (j,0))
    (F : (Fin 1 → ℝ) → (ConditionalPhase I → ℝ) → ℂ)
    (hF : ∀ ξ, Integrable (fun x => F x ξ))
    (h : ∀ (ξ : ConditionalPhase I → ℝ) (u : ℝ),
      let ξu : ConditionalPhase I → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
      (∫ x, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * F x ξ) =
        Complex.exp (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) *
        Complex.exp (-(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ)))
    (hc : ∀ᵐ x, Continuous (F x)) :
    ∀ᵐ x, ∀ ξ, F x ξ = (homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0) : ℂ) *
      Complex.exp (homodyneExponent V d j (x 0) ξ) := by
  apply ae_continuous_profiles_eq hc
  · exact Filter.Eventually.of_forall fun x => by
      unfold homodyneExponent
      have hw : Continuous (eraseHomodyne j : (ConditionalPhase I → ℝ) → (ConditionalPhase I → ℝ)) := by
        exact continuous_pi fun a => by by_cases H : a.1 = j <;> simp [eraseHomodyne,H] <;> fun_prop
      dsimp only
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
  · exact fun ξ => homodyne_joint_to_conditional_fixed V hV d j hv F ξ (hF ξ) (h ξ)

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix Filter
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.OperatorFactor

theorem characteristic_zero {I : Type} [Fintype I] (M : OscillatorKernel I)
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

theorem characteristic_smul {I : Type} [Fintype I] (M : OscillatorKernel I) (c : ℂ)
    (ξ : I × Fin 2 → ℝ) : oscillatorCharacteristic (c • M) ξ = c * oscillatorCharacteristic M ξ := by
  unfold oscillatorCharacteristic
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

theorem scaled_density {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) (hp : IsPosOp M)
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

/-- The conditional Gaussian law only needs the Fourier identity on the
given input and positivity and trace-class values of its outcome kernels. -/
theorem homodyne_normalized_from_profile {I : Type} [Fintype I] [DecidableEq I] (j : I)
    (M : (Fin 1 → ℝ) → OscillatorKernel I)
    (hM : ∀ᵐ x, IsTraceClass (M x) ∧ IsPosOp (M x))
    (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (hV : V.transpose = V)
    (d : I × Fin 2 → ℝ) (hv : 0 < V (j,0) (j,0))
    (hF : ∀ ξ, Integrable (fun x => oscillatorCharacteristic (M x) ξ))
    (hjoint : ∀ (ξ : I × Fin 2 → ℝ) (u : ℝ),
      let ξu := setModeX j u ξ
      (∫ x : Fin 1 → ℝ, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) *
        oscillatorCharacteristic (M x) ξ) =
        Complex.exp (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) *
        Complex.exp (-(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ)))
    (hContinuous : ∀ σ : State (Occupation I), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0) :
    ∀ᵐ x : Fin 1 → ℝ,
      let p := homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0)
      IsDensity (p⁻¹ • M x) ∧
      ∀ ξ, oscillatorCharacteristic (p⁻¹ • M x) ξ = Complex.exp (homodyneExponent V d j (x 0) ξ) := by
  let F (x : Fin 1 → ℝ) := oscillatorCharacteristic (M x)
  let p (x : Fin 1 → ℝ) := homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0)
  have hp (x : Fin 1 → ℝ) : 0 < p x := homodyneWeight_pos hv _ _
  have hz := homodyne_joint_to_conditional_fixed V hV d j hv F 0 (hF 0) (hjoint 0)
  have htrace : ∀ᵐ x, (∑' i, M x i i) = (p x : ℂ) := by
    filter_upwards [hz] with x hx
    rw [← characteristic_zero _ hZero]
    change F x 0 = (p x : ℂ)
    have he0 : homodyneExponent V d j (x 0) 0 = 0 := by
      unfold homodyneExponent
      have hw : eraseHomodyne j (0 : I × Fin 2 → ℝ) = 0 := by ext; simp [eraseHomodyne]
      simp [hw]
    simpa [p, he0] using hx
  have hD : ∀ᵐ x, IsDensity ((p x)⁻¹ • M x) := by
    filter_upwards [hM, htrace] with x hx htr
    exact scaled_density hx.1 hx.2 (hp x) htr
  have hc : ∀ᵐ x, Continuous (F x) := by
    filter_upwards [hD] with x hx
    have hn (ξ : I × Fin 2 → ℝ) : F x ξ = (p x : ℂ) *
        oscillatorCharacteristic ((p x)⁻¹ • M x) ξ := by
      rw [show ((p x)⁻¹ • M x) = (((p x)⁻¹ : ℝ) : ℂ) • M x by ext; rfl,
        characteristic_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hp x).ne', Complex.ofReal_one, one_mul]
    rw [show F x = _ from funext hn]
    exact continuous_const.mul (hContinuous ⟨_,hx⟩)
  have hcond := homodyne_joint_to_conditional V hV d j hv F hF hjoint hc
  filter_upwards [hD,hcond] with x hx he
  refine ⟨hx,fun ξ => ?_⟩
  rw [show ((p x)⁻¹ • M x) = (((p x)⁻¹ : ℝ) : ℂ) • M x by ext; rfl, characteristic_smul]
  change _ * F x ξ = _
  rw [he, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hp x).ne', Complex.ofReal_one, one_mul]

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.OperatorFactor

/-- Homodyne conditioning of one part of a joint Gaussian probe gives the
usual conditional Gaussian law on both parts, including the Fock reference. -/
theorem homodyne_reference_gaussian_conditioning {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (WI : WeylKernelAction I) (WA : WeylKernelAction A) (WIA : WeylKernelAction (I ⊕ A))
    (j : I) (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I)
    (hH : IsHomodyneReset j H) (ρ : State (Occupation I × Occupation A))
    (V : Matrix ((I ⊕ A) × Fin 2) ((I ⊕ A) × Fin 2) ℝ) (hV : V.transpose = V)
    (d : (I ⊕ A) × Fin 2 → ℝ) (hv : 0 < V (Sum.inl j,0) (Sum.inl j,0))
    (hρ : ∀ ξ, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow I A ℕ) (Equiv.sumArrowEquivProdArrow I A ℕ)) ξ =
        Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)))
    (hContinuous : ∀ σ : State (Occupation (I ⊕ A)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0) :
    ∀ᵐ x : Fin 1 → ℝ,
      let e := Equiv.sumArrowEquivProdArrow I A ℕ
      let p := homodyneWeight (V (Sum.inl j,0) (Sum.inl j,0)) (d (Sum.inl j,0)) (x 0)
      let M := (tensorApply (H x) ρ.coefficients).submatrix e e
      IsDensity (p⁻¹ • M) ∧
      ∀ ξ, oscillatorCharacteristic (p⁻¹ • M) ξ =
        Complex.exp (homodyneExponent V d (Sum.inl j) (x 0) ξ) := by
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  let M (x : Fin 1 → ℝ) : OscillatorKernel (I ⊕ A) :=
    (tensorApply (H x) ρ.coefficients).submatrix e e
  have hM : ∀ᵐ x, IsTraceClass (M x) ∧ IsPosOp (M x) := by
    filter_upwards [(instrument_on_density_countable_ancilla hH.1 ρ).1] with x hx
    exact ⟨traceClass_corner hx.1 _ _ e.injective e.injective,
      posSemidef_finite_quad ((finite_quad_posSemidef hx.2).submatrix e)⟩
  have hh (z : (I ⊕ A) × Fin 2 → ℝ) (u : ℝ) :
      let z₁ : I × Fin 2 → ℝ := fun p => z (Sum.inl p.1,p.2)
      let ω (x : Fin 1 → ℝ) := Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ))
      let c := Complex.exp (-(1/4 : ℂ) * (((z₁ (j,0))^2 + (z₁ (j,1))^2 : ℝ) : ℂ))
      Integrable (fun x => ω x * oscillatorCharacteristic (M x) z) ∧
      (∫ x, ω x * oscillatorCharacteristic (M x) z) =
        oscillatorCharacteristic (ρ.coefficients.submatrix e e) (setModeX (Sum.inl j) u z) * c := by
    dsimp only
    let ξ : I × Fin 2 → ℝ := fun p => z (Sum.inl p.1,p.2)
    let η : A × Fin 2 → ℝ := fun p => z (Sum.inr p.1,p.2)
    have h1 : disjointPhase ξ η = z := by
      funext ⟨p,i⟩
      cases p <;> rfl
    have h2 : disjointPhase (setModeX j u ξ) η = setModeX (Sum.inl j) u z := by
      funext ⟨p,i⟩
      cases p <;> simp [disjointPhase,setModeX,ξ,η]
    have h := homodyne_characteristic_with_reference WI WA WIA j H hH ρ ξ η u
    dsimp only at h
    rw [h1,h2] at h
    exact h
  refine homodyne_normalized_from_profile (Sum.inl j) M hM V hV d hv ?_ ?_ hContinuous hZero
  · intro z
    simpa using (hh z 0).1
  · intro z u
    exact (hh z u).2.trans (congrArg (· * Complex.exp
      (-(1/4 : ℂ) * (((z (Sum.inl j,0))^2 + (z (Sum.inl j,1))^2 : ℝ) : ℂ))) (hρ _))

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.OperatorFactor

def phaseJoin {I A : Type} (x : I × Fin 2 → ℝ) (y : A × Fin 2 → ℝ) :
    (I ⊕ A) × Fin 2 → ℝ := fun p => Sum.elim (fun i => x (i,p.2)) (fun a => y (a,p.2)) p.1

private def phaseLeft {I A : Type} (x : (I ⊕ A) × Fin 2 → ℝ) : I × Fin 2 → ℝ :=
  fun p => x (Sum.inl p.1,p.2)

private def phaseRight {I A : Type} (x : (I ⊕ A) × Fin 2 → ℝ) : A × Fin 2 → ℝ :=
  fun p => x (Sum.inr p.1,p.2)

theorem phaseJoin_split {I A : Type} (x : (I ⊕ A) × Fin 2 → ℝ) :
    phaseJoin (phaseLeft x) (phaseRight x) = x := by
  funext p
  rcases p with ⟨i,j⟩
  cases i <;> rfl

/-- Extend a pair of phase-space matrices to block-diagonal action on the
disjoint union of the two mode families. -/
def referenceBlock {I J A : Type} (L : Matrix (J × Fin 2) (I × Fin 2) ℝ)
    (C : Matrix (A × Fin 2) (A × Fin 2) ℝ) :
    Matrix ((J ⊕ A) × Fin 2) ((I ⊕ A) × Fin 2) ℝ :=
  fun i j => match i.1,j.1 with
    | Sum.inl u,Sum.inl v => L (u,i.2) (v,j.2)
    | Sum.inr u,Sum.inr v => C (u,i.2) (v,j.2)
    | _,_ => 0

private theorem referenceBlock_transpose {I J A : Type}
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (C : Matrix (A × Fin 2) (A × Fin 2) ℝ) :
    (referenceBlock L C).transpose = referenceBlock L.transpose C.transpose := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> rfl

private theorem referenceBlock_mulVec_join {I J A : Type} [Fintype I] [Fintype A]
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (C : Matrix (A × Fin 2) (A × Fin 2) ℝ)
    (x : I × Fin 2 → ℝ) (y : A × Fin 2 → ℝ) :
    referenceBlock L C *ᵥ phaseJoin x y = phaseJoin (L *ᵥ x) (C *ᵥ y) := by
  funext ⟨i,q⟩
  cases i <;> simp [Matrix.mulVec,dotProduct,referenceBlock,phaseJoin,Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_add_distrib]

theorem phaseJoin_dot {I A : Type} [Fintype I] [Fintype A]
    (x u : I × Fin 2 → ℝ) (y v : A × Fin 2 → ℝ) :
    phaseJoin x y ⬝ᵥ phaseJoin u v = x ⬝ᵥ u + y ⬝ᵥ v := by
  simp [dotProduct,phaseJoin,Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_add_distrib]
  ring

/-- The joint Gaussian covariance and displacement evolve by block-diagonal
congruence when a Gaussian channel acts on one part of a state. -/
theorem gaussian_channel_reference_covariance {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq A]
    (WI : WeylKernelAction I) (WJ : WeylKernelAction J) (WA : WeylKernelAction A)
    (WIA : WeylKernelAction (I ⊕ A)) (WJA : WeylKernelAction (J ⊕ A))
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (B : Matrix (J × Fin 2) (J × Fin 2) ℝ)
    (d : J × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel J)
    (hT : IsGaussianChannel L B d T) (ρ : State (Occupation I × Occupation A))
    (V : Matrix ((I ⊕ A) × Fin 2) ((I ⊕ A) × Fin 2) ℝ) (m : (I ⊕ A) × Fin 2 → ℝ)
    (hρ : ∀ u, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow I A ℕ) (Equiv.sumArrowEquivProdArrow I A ℕ)) u =
      Complex.exp (-(1 / 4 : ℂ) * ((u ⬝ᵥ V.mulVec u : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ u : ℝ) : ℂ))) :
    let e := Equiv.sumArrowEquivProdArrow J A ℕ
    let L' := referenceBlock (A := A) L 1
    let B' := referenceBlock (A := A) B 0
    let d' : (J ⊕ A) × Fin 2 → ℝ := phaseJoin d (0 : A × Fin 2 → ℝ)
    ∀ u, oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix e e) u =
      Complex.exp (-(1 / 4 : ℂ) * ((u ⬝ᵥ ((L' * V * L'.transpose + B') *ᵥ u) : ℝ) : ℂ) +
        Complex.I * (((L' *ᵥ m + d') ⬝ᵥ u : ℝ) : ℂ)) := by
  classical
  dsimp only
  intro u
  let L' := referenceBlock (A := A) L 1
  let B' := referenceBlock (A := A) B 0
  let d' : (J ⊕ A) × Fin 2 → ℝ := phaseJoin d (0 : A × Fin 2 → ℝ)
  let ξ := phaseLeft u
  let η := phaseRight u
  let e := Equiv.sumArrowEquivProdArrow J A ℕ
  let eI := Equiv.sumArrowEquivProdArrow I A ℕ
  let X := ρ.coefficients.submatrix eI eI
  have hu : phaseJoin ξ η = u := phaseJoin_split u
  have htrans : L'.transpose *ᵥ u = phaseJoin (L.transpose *ᵥ ξ) η := by
    change (referenceBlock L (1 : Matrix (A × Fin 2) (A × Fin 2) ℝ)).transpose *ᵥ u = _
    rw [referenceBlock_transpose, ← hu,referenceBlock_mulVec_join,transpose_one,one_mulVec]
  have hnoise : u ⬝ᵥ (B' *ᵥ u) = ξ ⬝ᵥ (B *ᵥ ξ) := by
    change u ⬝ᵥ (referenceBlock B (0 : Matrix (A × Fin 2) (A × Fin 2) ℝ) *ᵥ u) = _
    rw [← hu,referenceBlock_mulVec_join,zero_mulVec,phaseJoin_dot,dotProduct_zero,add_zero]
  have hshift : d' ⬝ᵥ u = d ⬝ᵥ ξ := by
    change phaseJoin d (0 : A × Fin 2 → ℝ) ⬝ᵥ u = _
    rw [← hu,phaseJoin_dot,zero_dotProduct,add_zero]
  have h := gaussian_characteristic_with_reference WI WJ WA WIA WJA L B d T hT ρ ξ η
  change oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix e e) (phaseJoin ξ η) =
    oscillatorCharacteristic X (phaseJoin (L.transpose *ᵥ ξ) η) *
      Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ B.mulVec ξ : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)) at h
  rw [hu,← htrans,← hnoise,← hshift,hρ,← Complex.exp_add] at h
  change oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix e e) u = _
  refine h.trans ?_
  have hm : m ⬝ᵥ (L'.transpose *ᵥ u) = (L' *ᵥ m) ⬝ᵥ u := by
    rw [Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
  congr 1
  rw [← gaussian_channel_quadratic L' V B' u,add_dotProduct,hm]
  push_cast
  ring

end GaussRepeaterNoGo.OperatorFactor

open Matrix

namespace GaussRepeaterNoGo.OperatorFactor

private def homodyneEraseMatrix {I : Type} [DecidableEq I] (j : I) :
    Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  diagonal (fun a => if a.1 = j then 0 else 1)

private def homodyneVacuumMatrix {I : Type} [DecidableEq I] (j : I) :
    Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  diagonal (fun a => if a.1 = j then 1 else 0)

private theorem eraseHomodyne_matrix {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (ξ : I × Fin 2 → ℝ) : homodyneEraseMatrix j *ᵥ ξ = eraseHomodyne j ξ := by
  ext a
  rw [homodyneEraseMatrix,mulVec_diagonal]
  by_cases h : a.1 = j <;> simp [eraseHomodyne,h]

/-- The conditional covariance is a Schur complement on the unmeasured modes
and the vacuum covariance on the reset mode. -/
noncomputable def homodyneResetCovariance {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) :
    Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  let k := (j, (0 : Fin 2))
  let q := fun a => V k a
  let L := homodyneEraseMatrix j
  L * (V - (V k k)⁻¹ • vecMulVec q q) * L + homodyneVacuumMatrix j

/-- The conditional displacement is obtained by Gaussian linear regression
and vanishes on the reset mode. -/
noncomputable def homodyneResetMean {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (d : I × Fin 2 → ℝ) (x : ℝ) :
    I × Fin 2 → ℝ :=
  let k := (j,(0 : Fin 2))
  homodyneEraseMatrix j *ᵥ (d + ((x - d k) / V k k) • (fun a => V k a))

theorem homodyneResetCovariance_symmetric {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (hV : V.transpose = V) :
    (homodyneResetCovariance j V).transpose = homodyneResetCovariance j V := by
  let k := (j, (0 : Fin 2))
  let q := fun a => V k a
  let L := homodyneEraseMatrix j
  have hL : L.transpose = L := Matrix.diagonal_transpose _
  have hD : (homodyneVacuumMatrix j).transpose = homodyneVacuumMatrix j := Matrix.diagonal_transpose _
  have hq : (vecMulVec q q).transpose = vecMulVec q q := by ext a b; exact mul_comm _ _
  change (L * (V - (V k k)⁻¹ • vecMulVec q q) * L + homodyneVacuumMatrix j).transpose = _
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_smul,hL,hD,hq,hV,Matrix.mul_assoc]
  simp only [homodyneResetCovariance,L,k,q,Matrix.mul_assoc]

/-- The conditional characteristic exponent is the standard Gaussian
exponent with the updated covariance and mean. -/
theorem homodyneExponent_eq_gaussian {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (d : I × Fin 2 → ℝ)
    (x : ℝ) (ξ : I × Fin 2 → ℝ) :
    homodyneExponent V d j x ξ =
      -(1/4 : ℂ) * ((ξ ⬝ᵥ (homodyneResetCovariance j V *ᵥ ξ) : ℝ) : ℂ) +
        Complex.I * ((homodyneResetMean j V d x ⬝ᵥ ξ : ℝ) : ℂ) := by
  let k := (j, (0 : Fin 2))
  let q := fun a => V k a
  let w := eraseHomodyne j ξ
  let L := homodyneEraseMatrix j
  have hL : L.transpose = L := Matrix.diagonal_transpose _
  have hLξ : L *ᵥ ξ = w := eraseHomodyne_matrix _ _
  have hVac : ξ ⬝ᵥ (homodyneVacuumMatrix j *ᵥ ξ) = ξ (j,0)^2 + ξ (j,1)^2 := by
    simp [homodyneVacuumMatrix,dotProduct,mulVec_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two,
      Finset.sum_add_distrib,Finset.sum_ite_eq',pow_two,mul_ite]
  have hpair (z : I × Fin 2 → ℝ) : ξ ⬝ᵥ (L *ᵥ z) = w ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose,hL,hLξ]
  have hQ : w ⬝ᵥ (vecMulVec q q *ᵥ w) = (q ⬝ᵥ w)^2 := by
    rw [vecMulVec_mulVec,dotProduct_smul,pow_two,dotProduct_comm w q,op_smul_eq_mul]
  have hcov : ξ ⬝ᵥ (homodyneResetCovariance j V *ᵥ ξ) =
      w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2 - ((V *ᵥ w) k)^2 / V k k := by
    change ξ ⬝ᵥ ((L * (V - (V k k)⁻¹ • vecMulVec q q) * L + homodyneVacuumMatrix j) *ᵥ ξ) = _
    rw [Matrix.add_mulVec,dotProduct_add,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hLξ,hpair,hVac,
      Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,hQ]
    change _ = w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2 - (q ⬝ᵥ w)^2 / V k k
    rw [div_eq_mul_inv]
    ring
  have hmean : homodyneResetMean j V d x ⬝ᵥ ξ =
      d ⬝ᵥ w + (V *ᵥ w) k * (x - d k) / V k k := by
    change (L *ᵥ (d + ((x-d k) / V k k) • q)) ⬝ᵥ ξ = _
    rw [dotProduct_comm _ ξ,hpair,dotProduct_add,dotProduct_smul,dotProduct_comm w d,dotProduct_comm w q]
    change _ = d ⬝ᵥ w + (q ⬝ᵥ w) * (x - d k) / V k k
    ring
  rw [hcov,hmean]
  change -((w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2 - ((V *ᵥ w) k)^2 / V k k : ℝ) : ℂ)/4 +
      Complex.I * ((d ⬝ᵥ w + (V *ᵥ w) k * (x - d k) / V k k : ℝ) : ℂ) = _
  ring

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.OperatorFactor

/-- Null sets can be removed at each measurement round before considering any
joint measurability of the protocol's adaptive choices. -/
def NestedRecordAE : (k : ℕ) → ((Fin k → ℝ) → Prop) → Prop
  | 0, f => f 0
  | k+1, f => NestedRecordAE k (fun past =>
      ∀ᵐ x : Fin 1 → ℝ, f (Fin.snoc past (x 0)))

theorem NestedRecordAE.mono {k : ℕ} {f g : (Fin k → ℝ) → Prop}
    (h : NestedRecordAE k f) (imp : ∀ x, f x → g x) : NestedRecordAE k g := by
  induction k with
  | zero => exact imp 0 h
  | succ k ih =>
    exact ih h (fun past hp => hp.mono fun x hx => imp (Fin.snoc past (x 0)) hx)

/-- Once the normalized joint state property is stable under local channels
and each homodyne step, it holds along the adaptive protocol, one almost-everywhere
quantifier for each outcome. The property applies to the unnormalized kernel. -/
theorem glocc_reference_preserves_nested {I A : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (own : I → Option (Fin r))
    (good : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ → Prop)
    (hChannel : ∀ (G : OscillatorKernel I → OscillatorKernel I) (p : Fin r),
      IsLocalGaussianChannel own (some p) G → ∀ X, good X → good (tensorApply G X))
    (hHomodyne : ∀ j : I, own j ≠ none →
      ∀ H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I,
        IsHomodyneReset j H → ∀ X, good X →
          ∀ᵐ x : Fin 1 → ℝ, good (tensorApply (H x) X))
    {k : ℕ} {T : (Fin k → ℝ) → OscillatorKernel I → OscillatorKernel I} (hT : IsGLOCC own k T)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ} (hX : good X) :
    NestedRecordAE k (fun x => good (tensorApply (T x) X)) := by
  induction hT with
  | nil => exact hX
  | @channel K T G hT hG ih =>
    refine ih.mono fun x hx => ?_
    obtain ⟨p,hp⟩ := hG x
    exact hChannel (G x) p hp (tensorApply (T x) X) hx
  | @homodyne K T j H hT hj hH ih =>
    simp only [NestedRecordAE,Fin.init_snoc,Fin.snoc_last]
    refine ih.mono fun past hp => ?_
    filter_upwards [hHomodyne (j past) (hj past) (H past) (hH past) _ hp] with x hx
    have he : (fun _ : Fin 1 => x 0) = x := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
    rw [he]
    exact hx

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity IsTraceClass tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.OperatorFactor

abbrev JointQuadrature (I A : Type) := (I ⊕ A) × Fin 2

noncomputable def gaussianWeylProfile {J : Type} [Fintype J] (V : Matrix J J ℝ)
    (m z : J → ℝ) : ℂ :=
  Complex.exp (-(1/4 : ℂ) * ((z ⬝ᵥ (V *ᵥ z) : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ z : ℝ) : ℂ))

def joinedKernel {I A : Type} (X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ) :
    OscillatorKernel (I ⊕ A) :=
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  X.submatrix e e

structure JointGaussianData {I A : Type} [Fintype I] [Fintype A]
    (X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ) where
  mass : ℝ
  mass_pos : 0 < mass
  state : State (Occupation I × Occupation A)
  covariance : Matrix (JointQuadrature I A) (JointQuadrature I A) ℝ
  mean : JointQuadrature I A → ℝ
  symmetric : covariance.transpose = covariance
  kernel : X = (mass : ℂ) • state.coefficients
  profile : ∀ z, oscillatorCharacteristic (joinedKernel state.coefficients) z =
    gaussianWeylProfile covariance mean z

private noncomputable def symmetricPart {J : Type} (M : Matrix J J ℝ) : Matrix J J ℝ :=
  (1 / 2 : ℝ) • (M + M.transpose)

private theorem symmetricPart_transpose {J : Type} (M : Matrix J J ℝ) :
    (symmetricPart M).transpose = symmetricPart M := by
  rw [symmetricPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,add_comm]

private theorem symmetricPart_profile {J : Type} [Fintype J]
    (M : Matrix J J ℝ) (m z : J → ℝ) :
    gaussianWeylProfile (symmetricPart M) m z = gaussianWeylProfile M m z := by
  have ht : z ⬝ᵥ (M.transpose *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := by
    rw [Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
  unfold gaussianWeylProfile
  have he : z ⬝ᵥ (symmetricPart M *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := by
    rw [symmetricPart,Matrix.smul_mulVec,Matrix.add_mulVec,dotProduct_smul,dotProduct_add,ht]
    change (1 / 2 : ℝ) * (z ⬝ᵥ (M *ᵥ z) + z ⬝ᵥ (M *ᵥ z)) = _
    ring
  rw [he]

/-- Acting by a Gaussian channel on the first part preserves the Gaussian
profile and the mass of a joint branch. -/
noncomputable def gaussian_reference_branch_channel {I J A : Type}
    [Fintype I] [Fintype J] [Fintype A] [DecidableEq A]
    (WI : WeylKernelAction I) (WJ : WeylKernelAction J) (WA : WeylKernelAction A)
    (WIA : WeylKernelAction (I ⊕ A)) (WJA : WeylKernelAction (J ⊕ A))
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (B : Matrix (J × Fin 2) (J × Fin 2) ℝ)
    (d : J × Fin 2 → ℝ) (G : OscillatorKernel I → OscillatorKernel J) (hG : IsGaussianChannel L B d G)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) :
    JointGaussianData (tensorApply G X) := by
  let Y := tensorApply G hX.state.coefficients
  let L' := referenceBlock (A := A) L 1
  let B' := referenceBlock (A := A) B 0
  let d' : JointQuadrature J A → ℝ := phaseJoin d (0 : A × Fin 2 → ℝ)
  let M := L' * hX.covariance * L'.transpose + B'
  let m := L' *ᵥ hX.mean + d'
  have hY : IsDensity Y := traceClassChannel_map_density_countable_ancilla G hG.1 hX.state
  have he : tensorApply G X = (hX.mass : ℂ) • Y := by
    exact (congrArg (tensorApply G) hX.kernel).trans
      (tensorApply_channel_smul hG.1 _ hX.state.density.1)
  refine ⟨hX.mass,hX.mass_pos,⟨Y,hY⟩,symmetricPart M,m,symmetricPart_transpose M,he,fun z => ?_⟩
  change oscillatorCharacteristic (joinedKernel Y) z = gaussianWeylProfile (symmetricPart M) m z
  rw [symmetricPart_profile]
  exact gaussian_channel_reference_covariance WI WJ WA WIA WJA L B d G hG hX.state
    hX.covariance hX.mean hX.profile z

private theorem reindex_density_on_equiv {I J : Type} {X : Matrix I I ℂ} (hX : IsDensity X)
    (e : J ≃ I) : IsDensity (X.submatrix e e) := by
  refine ⟨traceClass_corner hX.1 e e e.injective e.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef hX.2.1).submatrix e),e.summable_iff.mpr hX.2.2.1,?_⟩
  exact (e.tsum_eq (fun i => (X i i).re)).trans hX.2.2.2

/-- Almost every homodyne outcome of a joint Gaussian branch is Gaussian,
with the same joint covariance update as the finite phase-space calculation. -/
theorem gaussian_reference_branch_homodyne {I A : Type}
    [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (WI : WeylKernelAction I) (WA : WeylKernelAction A) (WIA : WeylKernelAction (I ⊕ A))
    (j : I) (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I)
    (hH : IsHomodyneReset j H)
    (hC : ∀ σ : State (Occupation (I ⊕ A)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) (hv : 0 < hX.covariance (Sum.inl j,0) (Sum.inl j,0)) :
    ∀ᵐ x, Nonempty (JointGaussianData (tensorApply (H x) X)) := by
  let k := ((Sum.inl j : I ⊕ A), (0 : Fin 2))
  let p (x : Fin 1 → ℝ) := homodyneWeight (hX.covariance k k) (hX.mean k) (x 0)
  let Y (x : Fin 1 → ℝ) := tensorApply (H x) hX.state.coefficients
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  have hsc := ae_tensorApply_instr_smul hH.1 (hX.mass : ℂ) hX.state.density.1
  have hCond := homodyne_reference_gaussian_conditioning WI WA WIA j H hH hX.state hX.covariance
    hX.symmetric hX.mean hv hX.profile hC hZero
  filter_upwards [hCond,hsc] with x hout hsc
  let Z₀ : OscillatorKernel (I ⊕ A) := (p x)⁻¹ • (Y x).submatrix e e
  let Z := Z₀.submatrix e.symm e.symm
  have hZd : IsDensity Z := reindex_density_on_equiv hout.1 e.symm
  have hZeq : Z = (p x)⁻¹ • Y x := by
    ext i l
    simp [Z,Z₀,Matrix.submatrix_apply,Matrix.smul_apply]
  have hpx : 0 < p x := homodyneWeight_pos hv _ _
  have hmass : tensorApply (H x) X = ((hX.mass * p x : ℝ) : ℂ) • Z := calc
    _ = tensorApply (H x) ((hX.mass : ℂ) • hX.state.coefficients) := congrArg (tensorApply (H x)) hX.kernel
    _ = (hX.mass : ℂ) • Y x := hsc
    _ = _ := by
      rw [hZeq,show ((p x)⁻¹ : ℝ) • Y x = (((p x)⁻¹ : ℝ) : ℂ) • Y x from rfl,smul_smul,
        ← Complex.ofReal_mul,mul_assoc,mul_inv_cancel₀ hpx.ne',mul_one]
  refine ⟨⟨hX.mass * p x,mul_pos hX.mass_pos hpx,⟨Z,hZd⟩,
    homodyneResetCovariance (Sum.inl j) hX.covariance,
    homodyneResetMean (Sum.inl j) hX.covariance hX.mean (x 0),
    homodyneResetCovariance_symmetric _ _ hX.symmetric,hmass,fun z => ?_⟩⟩
  have hkernel : joinedKernel Z = Z₀ := by
    ext i l
    simp [joinedKernel,Z,e,Matrix.submatrix_apply]
  change oscillatorCharacteristic (joinedKernel Z) z = _
  rw [hkernel]
  exact (hout.2 z).trans (congrArg Complex.exp (homodyneExponent_eq_gaussian _ _ _ _ _))

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity IsTraceClass tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.OperatorFactor


private theorem transfer_density_on_equiv {I J : Type} {X : Matrix I I ℂ} (hX : IsDensity X)
    (e : J ≃ I) : IsDensity (X.submatrix e e) := by
  refine ⟨traceClass_corner hX.1 e e e.injective e.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef hX.2.1).submatrix e),e.summable_iff.mpr hX.2.2.1,?_⟩
  exact (e.tsum_eq (fun i => (X i i).re)).trans hX.2.2.2

/-- Almost every homodyne outcome of a joint Gaussian branch is Gaussian,
with the same joint covariance update as the finite phase-space calculation. -/
theorem gaussian_reference_branch_homodyne_with_covariance {I A : Type}
    [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (WI : WeylKernelAction I) (WA : WeylKernelAction A) (WIA : WeylKernelAction (I ⊕ A))
    (j : I) (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I)
    (hH : IsHomodyneReset j H)
    (hC : ∀ σ : State (Occupation (I ⊕ A)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) (hv : 0 < hX.covariance (Sum.inl j,0) (Sum.inl j,0)) :
    ∀ᵐ x, ∃ hY : JointGaussianData (tensorApply (H x) X),
      hY.covariance = homodyneResetCovariance (Sum.inl j) hX.covariance := by
  let k := ((Sum.inl j : I ⊕ A), (0 : Fin 2))
  let p (x : Fin 1 → ℝ) := homodyneWeight (hX.covariance k k) (hX.mean k) (x 0)
  let Y (x : Fin 1 → ℝ) := tensorApply (H x) hX.state.coefficients
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  have hsc := ae_tensorApply_instr_smul hH.1 (hX.mass : ℂ) hX.state.density.1
  have hCond := homodyne_reference_gaussian_conditioning WI WA WIA j H hH hX.state hX.covariance
    hX.symmetric hX.mean hv hX.profile hC hZero
  filter_upwards [hCond,hsc] with x hout hsc
  let Z₀ : OscillatorKernel (I ⊕ A) := (p x)⁻¹ • (Y x).submatrix e e
  let Z := Z₀.submatrix e.symm e.symm
  have hZd : IsDensity Z := transfer_density_on_equiv hout.1 e.symm
  have hZeq : Z = (p x)⁻¹ • Y x := by
    ext i l
    simp [Z,Z₀,Matrix.submatrix_apply,Matrix.smul_apply]
  have hpx : 0 < p x := homodyneWeight_pos hv _ _
  have hmass : tensorApply (H x) X = ((hX.mass * p x : ℝ) : ℂ) • Z := calc
    _ = tensorApply (H x) ((hX.mass : ℂ) • hX.state.coefficients) := congrArg (tensorApply (H x)) hX.kernel
    _ = (hX.mass : ℂ) • Y x := hsc
    _ = _ := by
      rw [hZeq,show ((p x)⁻¹ : ℝ) • Y x = (((p x)⁻¹ : ℝ) : ℂ) • Y x from rfl,smul_smul,
        ← Complex.ofReal_mul,mul_assoc,mul_inv_cancel₀ hpx.ne',mul_one]
  refine ⟨⟨hX.mass * p x,mul_pos hX.mass_pos hpx,⟨Z,hZd⟩,
    homodyneResetCovariance (Sum.inl j) hX.covariance,
    homodyneResetMean (Sum.inl j) hX.covariance hX.mean (x 0),
    homodyneResetCovariance_symmetric _ _ hX.symmetric,hmass,fun z => ?_⟩, rfl⟩
  have hkernel : joinedKernel Z = Z₀ := by
    ext i l
    simp [joinedKernel,Z,e,Matrix.submatrix_apply]
  change oscillatorCharacteristic (joinedKernel Z) z = _
  rw [hkernel]
  exact (hout.2 z).trans (congrArg Complex.exp (homodyneExponent_eq_gaussian _ _ _ _ _))

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (IsValidCov Omega)

namespace GaussRepeaterNoGo.OperatorFactor

/-- Restriction to a subset of modes retains the uncertainty inequality. -/
theorem valid_covariance_subsystem {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : J ↪ I) (V : OscillatorCovariance I) (hV : IsValidCov V) :
    IsValidCov (V.submatrix (fun a : J × Fin 2 => (e a.1,a.2)) (fun a : J × Fin 2 => (e a.1,a.2))) := by
  let f : J × Fin 2 → I × Fin 2 := fun a => (e a.1,a.2)
  have he : (Omega I).submatrix f f = Omega J := by
    ext ⟨a,k⟩ ⟨b,l⟩
    by_cases h : a = b <;> simp [Omega,f,h,e.injective.eq_iff]
  refine ⟨?_,?_⟩
  · rw [Matrix.transpose_submatrix,hV.1]
  · have h := hV.2.submatrix f
    convert h using 1
    ext a b
    exact congrArg (fun z : ℝ => (V (f a) (f b) : ℂ) + Complex.I * (z : ℂ))
      ((congrFun (congrFun he a) b).symm)


end GaussRepeaterNoGo.OperatorFactor

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion rankOne State)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.OperatorFactor

abbrev GroupPhase (n : ℕ) := Fin n ⊕ Fin n

noncomputable def groupAmp {n : ℕ} (t : GroupPhase n → ℝ) (j : Fin n) : ℂ :=
    (-(t (Sum.inr j) : ℂ) + Complex.I * (t (Sum.inl j) : ℂ)) / (Real.sqrt 2 : ℂ)

theorem groupAmp_add {n : ℕ} (x y : GroupPhase n → ℝ) : groupAmp (x+y) = groupAmp x + groupAmp y := by
  funext j
  simp only [groupAmp,Pi.add_apply]
  push_cast
  ring

theorem groupAmp_neg {n : ℕ} (x : GroupPhase n → ℝ) : groupAmp (-x) = -groupAmp x := by
  funext j
  simp only [groupAmp,Pi.neg_apply]
  push_cast
  ring

private theorem groupAmp_zero {n : ℕ} : groupAmp (0 : GroupPhase n → ℝ) = 0 := by
  funext j
  simp [groupAmp]

private theorem groupAmp_surjective (n : ℕ) : Function.Surjective (groupAmp (n := n)) := by
  intro a
  refine ⟨Sum.elim (fun i => Real.sqrt 2 * (a i).im) (fun i => -(Real.sqrt 2 * (a i).re)), ?_⟩
  funext j
  unfold groupAmp
  simp only [Sum.elim_inl,Sum.elim_inr,Complex.ofReal_neg,Complex.ofReal_mul,neg_neg]
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  apply (div_eq_iff h2).2
  calc
    _ = ((a j).re + Complex.I * (a j).im) * (Real.sqrt 2 : ℂ) := by ring
    _ = _ := by rw [mul_comm Complex.I, Complex.re_add_im]

noncomputable def groupOmega (n : ℕ) : Matrix (GroupPhase n) (GroupPhase n) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0

private theorem groupOmega_mulVec {n : ℕ} (y : GroupPhase n → ℝ) :
    groupOmega n *ᵥ y = Sum.elim (fun i => y (Sum.inr i)) (fun i => -y (Sum.inl i)) := by
  funext i
  cases i with
  | inl i => simp [groupOmega,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,Matrix.zero_apply]
  | inr i => simp [groupOmega,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,Matrix.zero_apply]

theorem groupPhase_formula {n : ℕ} (x y : GroupPhase n → ℝ) :
    displacementPhase (groupAmp x) (groupAmp y) =
      Complex.exp (-(Complex.I / 2) * ((x ⬝ᵥ (groupOmega n *ᵥ y) : ℝ) : ℂ)) := by
  unfold displacementPhase
  rw [← Complex.exp_sum]
  congr 1
  have hphase (j : Fin n) : (groupAmp x j * star (groupAmp y j) - star (groupAmp x j) * groupAmp y j) / 2 =
      -(Complex.I / 2) * (((x (Sum.inl j)*y (Sum.inr j) - x (Sum.inr j)*y (Sum.inl j)) : ℝ) : ℂ) := by
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
    have h2 : (Real.sqrt 2 : ℂ)^2 = 2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
    simp only [groupAmp, Complex.star_def,map_div₀,map_add,map_neg,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    field_simp
    rw [h2]
    ring
  simp_rw [hphase, ← Finset.mul_sum, ← Complex.ofReal_sum]
  congr 2
  rw [groupOmega_mulVec]
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib,sub_eq_add_neg]

def groupedProbe {n : ℕ} (t : GroupPhase n → ℝ) : Fin n × Fin 2 → ℝ :=
  fun a => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)

theorem grouped_productDisplacement {n : ℕ} (t : GroupPhase n → ℝ) :
    productDisplacement (groupAmp t) = oscillatorWeylKernel (groupedProbe t) := by
  funext u v
  unfold productDisplacement oscillatorWeylKernel
  apply Finset.prod_congr rfl
  intro j _
  simp [groupAmp,groupedProbe]


end GaussRepeaterNoGo.OperatorFactor

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.OperatorFactor

def occupationEquiv {I J : Type} (e : I ≃ J) : Occupation I ≃ Occupation J :=
  Equiv.arrowCongr e (Equiv.refl ℕ)

theorem reindex_density {I J : Type} {X : Matrix I I ℂ} (hX : IsDensity X) (f : J ≃ I) :
    IsDensity (X.submatrix f f) := by
  refine ⟨traceClass_corner hX.1 f f f.injective f.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef hX.2.1).submatrix f),
    f.summable_iff.mpr hX.2.2.1,?_⟩
  exact (f.tsum_eq (fun a => (X a a).re)).trans hX.2.2.2

theorem characteristic_reindex_modes {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (X : Matrix (Occupation J) (Occupation J) ℂ) (z : I × Fin 2 → ℝ) :
    oscillatorCharacteristic (X.submatrix (occupationEquiv e) (occupationEquiv e)) z =
      oscillatorCharacteristic X (fun a => z (e.symm a.1,a.2)) := by
  let f := occupationEquiv e
  let z' (a : J × Fin 2) := z (e.symm a.1,a.2)
  have hW (u v : Occupation I) : oscillatorWeylKernel z u v =
      oscillatorWeylKernel z' (f u) (f v) := by
    unfold oscillatorWeylKernel
    rw [← e.prod_comp]
    simp [f,occupationEquiv,z']
  change (∑' u, ∑' v, X (f u) (f v) * oscillatorWeylKernel z v u) = _
  simp_rw [hW]
  calc
    _ = ∑' u : Occupation I, ∑' v : Occupation J, X (f u) v * oscillatorWeylKernel z' v (f u) :=
      tsum_congr (fun u => f.tsum_eq (fun v => X (f u) v * oscillatorWeylKernel z' v (f u)))
    _ = _ := f.tsum_eq (fun u : Occupation J => ∑' v : Occupation J, X u v * oscillatorWeylKernel z' v u)

theorem finite_mode_state_ext_characteristic {I : Type} [Fintype I]
    (hFin : ∀ {n : ℕ} (ρ σ : State (Occupation (Fin n))),
      (∀ z, oscillatorCharacteristic ρ.coefficients z = oscillatorCharacteristic σ.coefficients z) →
      ρ.coefficients = σ.coefficients)
    (ρ σ : State (Occupation I))
    (h : ∀ z, oscillatorCharacteristic ρ.coefficients z = oscillatorCharacteristic σ.coefficients z) :
    ρ.coefficients = σ.coefficients := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := occupationEquiv e
  let ρ' : State (Occupation (Fin (Fintype.card I))) :=
    ⟨ρ.coefficients.submatrix f f,reindex_density ρ.density f⟩
  let σ' : State (Occupation (Fin (Fintype.card I))) :=
    ⟨σ.coefficients.submatrix f f,reindex_density σ.density f⟩
  have he := hFin ρ' σ' (fun z => by
    change oscillatorCharacteristic (ρ.coefficients.submatrix f f) z =
      oscillatorCharacteristic (σ.coefficients.submatrix f f) z
    rw [characteristic_reindex_modes e,characteristic_reindex_modes e]
    exact h _)
  ext i j
  have hE := congrFun (congrFun he (f.symm i)) (f.symm j)
  change ρ.coefficients (f (f.symm i)) (f (f.symm j)) = σ.coefficients (f (f.symm i)) (f (f.symm j)) at hE
  simpa only [Equiv.apply_symm_apply] using hE

theorem jointGaussian_data_eq_of_profile {I J : Type} [Fintype I] [Fintype J]
    (hFin : ∀ {n : ℕ} (ρ σ : State (Occupation (Fin n))),
      (∀ z, oscillatorCharacteristic ρ.coefficients z = oscillatorCharacteristic σ.coefficients z) →
      ρ.coefficients = σ.coefficients)
    {X Y : Matrix (Occupation I × Occupation J) (Occupation I × Occupation J) ℂ}
    (hX : JointGaussianData X) (hY : JointGaussianData Y)
    (hp : hX.mass = hY.mass) (hV : hX.covariance = hY.covariance) (hd : hX.mean = hY.mean) :
    X = Y := by
  let f := Equiv.sumArrowEquivProdArrow I J ℕ
  have hm := finite_mode_state_ext_characteristic hFin
    (⟨joinedKernel hX.state.coefficients,reindex_density hX.state.density f⟩ : State (Occupation (I ⊕ J)))
    (⟨joinedKernel hY.state.coefficients,reindex_density hY.state.density f⟩ : State (Occupation (I ⊕ J)))
    (fun z => by dsimp only; rw [hX.profile,hY.profile,hV,hd])
  have he : hX.state.coefficients = hY.state.coefficients := by
    ext i j
    have h' := congrFun (congrFun hm (f.symm i)) (f.symm j)
    change hX.state.coefficients (f (f.symm i)) (f (f.symm j)) =
      hY.state.coefficients (f (f.symm i)) (f (f.symm j)) at h'
    simpa only [Equiv.apply_symm_apply] using h'
  rw [hX.kernel,hY.kernel,hp,he]

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open scoped ComplexOrder
open GaussEITomo (Omega IsSymplectic IsValidCov)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorCovariance oscillatorCharacteristic)

namespace GaussRepeaterNoGo.OperatorFactor

private theorem omegaGrouped_sq (n : ℕ) : groupOmega n * groupOmega n = -1 := by
  unfold groupOmega
  rw [Matrix.fromBlocks_multiply]
  ext a b
  cases a <;> cases b <;> simp [Matrix.one_apply]

theorem grouped_symplectic_inverse {n : ℕ} (S : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (hS : S * groupOmega n * S.transpose = groupOmega n) :
    ∃ R, S*R = 1 ∧ R*S = 1 ∧ S.transpose * groupOmega n * S = groupOmega n ∧
      R * groupOmega n * R.transpose = groupOmega n := by
  let Ω := groupOmega n
  let R := -(Ω * S.transpose * Ω)
  have hΩ : Ω * Ω = -1 := omegaGrouped_sq n
  have hSR : S*R = 1 := by
    calc
      _ = -(S * Ω * S.transpose * Ω) := by unfold R; noncomm_ring
      _ = _ := by rw [hS,hΩ,neg_neg]
  have hRS : R*S = 1 := mul_eq_one_comm.mp hSR
  have hSt : S.transpose * Ω * S = Ω := by
    have he := congrArg (fun M : Matrix (GroupPhase n) (GroupPhase n) ℝ => Ω * M) hRS
    change Ω * (-(Ω * S.transpose * Ω) * S) = Ω * 1 at he
    calc
      _ = -(Ω * Ω) * (S.transpose * Ω * S) := by rw [hΩ,neg_neg,one_mul]
      _ = Ω * (-(Ω * S.transpose * Ω) * S) := by noncomm_ring
      _ = _ := by simpa only [mul_one] using he
  refine ⟨R,hSR,hRS,hSt,?_⟩
  calc
    _ = R * (S * Ω * S.transpose) * R.transpose := by rw [hS]
    _ = (R*S) * Ω * (R*S).transpose := by rw [Matrix.transpose_mul]; noncomm_ring
    _ = _ := by simp [hRS,Ω]

theorem grouped_symplectic_pure {n : ℕ} (S : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (hS : S * groupOmega n * S.transpose = groupOmega n) :
    ((1/2 : ℝ) • (S * S.transpose)).PosDef ∧
      ((1/2 : ℝ) • (S * S.transpose)) * groupOmega n * ((1/2 : ℝ) • (S * S.transpose)) =
        (1/4 : ℝ) • groupOmega n := by
  obtain ⟨R,hSR,_,hSt,_⟩ := grouped_symplectic_inverse S hS
  have hRi : R.transpose * S.transpose = 1 := by rw [← Matrix.transpose_mul,hSR,Matrix.transpose_one]
  have hi : Function.Injective S.transpose.mulVec := by
    intro x y h
    have he := congrArg (fun z => R.transpose *ᵥ z) h
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hRi,Matrix.one_mulVec,Matrix.one_mulVec] at he
  have hd : ((1/2 : ℝ) • (1 : Matrix (GroupPhase n) (GroupPhase n) ℝ)).PosDef := by
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.diagonal fun _ => by norm_num
  refine ⟨?_,?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one] using hd.conjTranspose_mul_mul_same hi
  · have hp : S * S.transpose * groupOmega n * (S * S.transpose) = groupOmega n := by
      calc
        _ = S * (S.transpose * groupOmega n * S) * S.transpose := by noncomm_ring
        _ = _ := hSt.symm ▸ hS
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [hp]
    norm_num

def groupedCoordinates {I : Type} {n : ℕ} (e : Fin n ≃ I) : GroupPhase n ≃ I × Fin 2 where
  toFun := Sum.elim (fun i => (e i,0)) (fun i => (e i,1))
  invFun a := if a.2 = 0 then Sum.inl (e.symm a.1) else Sum.inr (e.symm a.1)
  left_inv a := by cases a <;> simp
  right_inv := by
    rintro ⟨i,k⟩
    fin_cases k <;> simp

theorem omega_grouped_coordinates {I : Type} [DecidableEq I] {n : ℕ} (e : Fin n ≃ I) :
    (Omega I).submatrix (groupedCoordinates e) (groupedCoordinates e) = groupOmega n := by
  ext a b
  cases a <;> cases b <;>
    simp [Omega,groupOmega,groupedCoordinates,Matrix.one_apply] <;> split <;> simp_all

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open scoped ComplexOrder
open GaussEITomo (Omega IsSymplectic IsValidCov)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorCovariance oscillatorCharacteristic)

namespace GaussRepeaterNoGo.OperatorFactor

private theorem real_posSemidef_of_complexified {J : Type} [Fintype J]
    (V : Matrix J J ℝ) (hV : (cplx V).PosSemidef) : V.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_,?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    have h := hV.isHermitian.apply i j
    exact_mod_cast (by simpa [cplx,Complex.star_def] using h :
      (V j i : ℂ) = (V i j : ℂ))
  · intro x
    have h := hV.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have hEq : star (fun i => (x i : ℂ)) ⬝ᵥ (cplx V *ᵥ fun i => (x i : ℂ)) =
        ((star x ⬝ᵥ (V *ᵥ x) : ℝ) : ℂ) := by
      simp [dotProduct,Matrix.mulVec,cplx,Pi.star_apply]
    rw [hEq] at h
    exact (RCLike.ofReal_nonneg (K := ℂ)).mp h

theorem gaussian_profile_realization {I : Type} [Fintype I] [DecidableEq I]
    (G : ∀ {n : ℕ}, State (Occupation (Fin n)) → (GroupPhase n → ℝ) →
      Matrix (GroupPhase n) (GroupPhase n) ℝ → Prop)
    (hPure : ∀ {n : ℕ} (U : Matrix (GroupPhase n) (GroupPhase n) ℝ), U.PosDef →
      U * groupOmega n * U = (1/4 : ℝ) • groupOmega n → ∃ τ, G τ 0 U)
    (hAdd : ∀ {n : ℕ} (τ : State (Occupation (Fin n))) (U : Matrix (GroupPhase n) (GroupPhase n) ℝ),
      G τ 0 U → ∀ (m : GroupPhase n → ℝ) (W : Matrix (GroupPhase n) (GroupPhase n) ℝ),
        (W-U).PosSemidef → ∃ σ, G σ m W)
    (hProfile : ∀ {n : ℕ} (σ : State (Occupation (Fin n))) (d : GroupPhase n → ℝ)
      (W : Matrix (GroupPhase n) (GroupPhase n) ℝ), G σ d W →
      ∀ z, oscillatorCharacteristic σ.coefficients z = gaussianWeylProfile
        (fun i j => 2 * W ((groupedCoordinates (Equiv.refl _)).symm i)
          ((groupedCoordinates (Equiv.refl _)).symm j))
        (d ∘ (groupedCoordinates (Equiv.refl _)).symm) z)
    (V : OscillatorCovariance I) (m : I × Fin 2 → ℝ)
    (S : OscillatorCovariance I) (hS : IsSymplectic S)
    (hD : (cplx V - cplx (S * S.transpose)).PosSemidef) :
    ∃ σ : State (Occupation I), ∀ z,
      oscillatorCharacteristic σ.coefficients z = gaussianWeylProfile V m z := by
  classical
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let f := groupedCoordinates e
  let Q := S.submatrix f f
  let U := (1/2 : ℝ) • (Q * Q.transpose)
  let W := (1/2 : ℝ) • (V.submatrix f f)
  have hQ : Q * groupOmega n * Q.transpose = groupOmega n := by
    unfold Q
    rw [← omega_grouped_coordinates e,Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv (e₂ := f),
      Matrix.submatrix_mul_equiv (e₂ := f),hS]
  obtain ⟨hU,hUp⟩ := grouped_symplectic_pure Q hQ
  obtain ⟨τ,hτ⟩ := hPure U hU hUp
  have hV : (V - S * S.transpose).PosSemidef := by
    apply real_posSemidef_of_complexified
    convert hD using 1
    ext i j
    simp [cplx]
  have hW : (W-U).PosSemidef := by
    have hh := (hV.submatrix f).smul (by norm_num : 0 ≤ (1/2 : ℝ))
    convert hh using 1
    change (1/2 : ℝ) • V.submatrix f f - (1/2 : ℝ) • (Q * Q.transpose) =
      (1/2 : ℝ) • ((V - S * S.transpose).submatrix f f)
    rw [← smul_sub,Matrix.submatrix_sub]
    unfold Q
    rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv (e₂ := f)]
    rfl
  obtain ⟨σ,hσ⟩ := hAdd τ U hτ (m ∘ f) W hW
  let g := occupationEquiv e.symm
  refine ⟨⟨σ.coefficients.submatrix g g,reindex_density σ.density g⟩,?_⟩
  intro z
  dsimp only
  rw [characteristic_reindex_modes e.symm,hProfile _ _ _ hσ]
  let b := Equiv.prodCongr e (Equiv.refl (Fin 2))
  have hf (a : Fin n × Fin 2) : f ((groupedCoordinates (Equiv.refl (Fin n))).symm a) = b a := by
    rcases a with ⟨i,k⟩
    fin_cases k <;> simp [f,b,groupedCoordinates]
  have h2 (x : ℝ) : 2 * ((1/2 : ℝ) * x) = x := by ring
  simp only [Function.comp_apply,W,Matrix.smul_apply,Matrix.submatrix_apply,smul_eq_mul,hf,h2]
  have hd : (m ∘ f) ∘ (groupedCoordinates (Equiv.refl (Fin n))).symm = m ∘ b := by
    funext i
    exact congrArg m (hf i)
  rw [hd]
  have hz : (fun a : Fin n × Fin 2 => z (e.symm.symm a.1,a.2)) = z ∘ b := by
    funext i
    rcases i with ⟨i,k⟩
    rfl
  rw [hz]
  unfold gaussianWeylProfile
  have hm : ((m ∘ b) ⬝ᵥ (z ∘ b)) = m ⬝ᵥ z := b.sum_comp (fun i => m i * z i)
  have hv : (z ∘ b) ⬝ᵥ ((fun i j => V (b i) (b j) : Matrix _ _ ℝ) *ᵥ (z ∘ b)) =
      z ⬝ᵥ (V *ᵥ z) := by
    simp only [dotProduct,Matrix.mulVec,Function.comp_apply]
    calc
      _ = ∑ i : Fin n × Fin 2, z (b i) * ∑ j : I × Fin 2, V (b i) j * z j :=
        Finset.sum_congr rfl fun i _ =>
          congrArg (fun a : ℝ => z (b i) * a) (b.sum_comp fun j => V (b i) j * z j)
      _ = _ := b.sum_comp (fun i : I × Fin 2 => z i * ∑ j : I × Fin 2, V i j * z j)
  rw [hm,hv]

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel OscillatorCovariance)
open GaussEITomo (Omega IsSymplectic)

namespace GaussRepeaterNoGo.OperatorFactor

private theorem grouped_omega_transpose (n : ℕ) : (groupOmega n).transpose = -groupOmega n := by
  ext a b
  cases a <;> cases b <;> simp [groupOmega,Matrix.one_apply,eq_comm]

private theorem grouped_omega_invert (n : ℕ) : groupOmega n * groupOmega n = -1 := by
  unfold groupOmega
  rw [Matrix.fromBlocks_multiply]
  ext a b
  cases a <;> cases b <;> simp [Matrix.one_apply]

private theorem grouped_displacement_commute {n : ℕ} {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (W : (Fin n → ℂ) → H →ₗᵢ[ℂ] H)
    (hW : ∀ a b x, W a (W b x) = displacementPhase a b • W (a+b) x)
    (d t : GroupPhase n → ℝ) (x : H) :
    let e := groupOmega n *ᵥ d
    W (groupAmp t) (W (groupAmp e) x) =
      Complex.exp (Complex.I * ((d ⬝ᵥ t : ℝ) : ℂ)) • W (groupAmp e) (W (groupAmp t) x) := by
  intro e
  have he : t ⬝ᵥ (groupOmega n *ᵥ e) = -(d ⬝ᵥ t) := by
    dsimp only [e]
    rw [Matrix.mulVec_mulVec,grouped_omega_invert,Matrix.neg_mulVec,Matrix.one_mulVec,dotProduct_neg,
      dotProduct_comm t d]
  have hs : e ⬝ᵥ (groupOmega n *ᵥ t) = -(t ⬝ᵥ (groupOmega n *ᵥ e)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,grouped_omega_transpose,
      Matrix.neg_mulVec,neg_dotProduct,dotProduct_comm]
  rw [hW,hW,groupPhase_formula,groupPhase_formula,hs,he,neg_neg,smul_smul]
  rw [add_comm (groupAmp t) (groupAmp e),← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem symplectic_gaussian_channel {n : ℕ}
    (W : WeylKernelAction (Fin n))
    (V : (Fin n → ℂ) → Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)))
    (hV : ∀ (a : Fin n → ℂ) (x : Hilbert (Occupation (Fin n))) (i : Occupation (Fin n)),
      HasSum (fun j => productDisplacement a i j * x j) (V a x i))
    (hMul : ∀ a b x, V a (V b x) = displacementPhase a b • V (a+b) x)
    (hSymp : ∀ T : Matrix (GroupPhase n) (GroupPhase n) ℝ,
      T.transpose * groupOmega n * T = groupOmega n →
      ∃ U : Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)),
        ∀ (t : GroupPhase n → ℝ) x, U (V (groupAmp t) x) = V (groupAmp (T *ᵥ t)) (U x))
    (S : OscillatorCovariance (Fin n)) (hS : IsSymplectic S) (δ : Fin n × Fin 2 → ℝ) :
    ∃ T : OscillatorKernel (Fin n) → OscillatorKernel (Fin n), IsGaussianChannel S 0 δ T := by
  classical
  let f := groupedCoordinates (Equiv.refl (Fin n))
  let M := S.submatrix f f
  have hM : M * groupOmega n * M.transpose = groupOmega n := by
    unfold M
    rw [← omega_grouped_coordinates (Equiv.refl (Fin n)), Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv (e₂ := f),Matrix.submatrix_mul_equiv (e₂ := f),hS]
  obtain ⟨R,hMR,_,_,hR⟩ := grouped_symplectic_inverse M hM
  have hT : R.transpose.transpose * groupOmega n * R.transpose = groupOmega n := by
    rw [Matrix.transpose_transpose,hR]
  obtain ⟨U,hU⟩ := hSymp R.transpose hT
  have hF (t : GroupPhase n → ℝ) : groupedProbe t = t ∘ f.symm := by
    funext i
    rcases i with ⟨i,k⟩
    by_cases hk : k = 0 <;> simp [groupedProbe,f,groupedCoordinates,hk]
  have hW (ξ : Fin n × Fin 2 → ℝ) (x : Hilbert (Occupation (Fin n))) :
      W.apply ξ x = V (groupAmp (ξ ∘ f)) x := by
    have he : groupedProbe (ξ ∘ f) = ξ := by rw [hF]; ext i; simp
    ext i
    apply (W.row ξ x i).unique
    simpa only [grouped_productDisplacement,he] using hV (groupAmp (ξ ∘ f)) x i
  have hArg (ξ : Fin n × Fin 2 → ℝ) : (S.transpose *ᵥ ξ) ∘ f = M.transpose *ᵥ (ξ ∘ f) := by
    funext i
    exact (f.sum_comp (fun j => S j (f i) * ξ j)).symm
  let d := δ ∘ f
  let e := groupOmega n *ᵥ d
  let B := (V (groupAmp e)).comp U
  let F := numberBasis (Occupation (Fin n))
  let C : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ := fun i j => B (F j) i
  have hC (x : Hilbert (Occupation (Fin n))) (i : Occupation (Fin n)) :
      HasSum (fun j => C i j * x j) (B x i) := by
    have hs := (lp.evalCLM ℂ (fun _ : Occupation (Fin n) => ℂ) 2 i).hasSum
      (B.toContinuousLinearMap.hasSum (F.hasSum_repr x))
    refine hs.congr_fun fun j => ?_
    have hr : F.repr x j = x j := rfl
    change C i j * x j = (B (F.repr x j • F j)) i
    rw [map_smul,hr]
    change C i j * x j = x j * C i j
    ac_rfl
  refine ⟨_,gaussian_channel_of_weyl_intertwining W C B hC S δ ?_⟩
  intro ξ x
  let t := ξ ∘ f
  have hi := hU (M.transpose *ᵥ t) x
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,hMR,Matrix.transpose_one,Matrix.one_mulVec] at hi
  have hp : d ⬝ᵥ t = δ ⬝ᵥ ξ := f.sum_comp (fun i => δ i * ξ i)
  rw [hW,hW,hArg]
  change V (groupAmp t) (V (groupAmp e) (U x)) =
    Complex.exp (Complex.I * ((δ ⬝ᵥ ξ : ℝ) : ℂ)) •
      V (groupAmp e) (U (V (groupAmp (M.transpose *ᵥ t)) x))
  rw [hi,← hp]
  exact grouped_displacement_commute V hMul d t (U x)

end GaussRepeaterNoGo.OperatorFactor

open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance OscillatorKernel)
open QAlgorithms.Papers.Independent.Dependency50.P33 (tensorApply)

namespace GaussRepeaterNoGo.OperatorFactor

theorem gaussian_reference_channel_covariance_exact {I O A : Type}
    [Fintype I] [Fintype O] [Fintype A] [DecidableEq A]
    (WI : WeylKernelAction I) (WO : WeylKernelAction O) (WA : WeylKernelAction A)
    (WIA : WeylKernelAction (I ⊕ A)) (WOA : WeylKernelAction (O ⊕ A))
    (L : Matrix (O × Fin 2) (I × Fin 2) ℝ) (B : OscillatorCovariance O)
    (d : O × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel O)
    (hT : IsGaussianChannel L B d T) (hB : B.transpose = B)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) :
    (gaussian_reference_branch_channel WI WO WA WIA WOA L B d T hT hX).covariance =
      channelAll (referenceBlock L (1 : OscillatorCovariance A))
        (referenceBlock B (0 : OscillatorCovariance A)) hX.covariance := by
  let L' := referenceBlock L (1 : OscillatorCovariance A)
  let B' := referenceBlock B (0 : OscillatorCovariance A)
  have hB' : B'.transpose = B' := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i with i | i <;> rcases j with j | j <;> try rfl
    exact congrFun (congrFun hB (i,a)) (j,b)
  let C := channelAll L' B' hX.covariance
  have hC : C.transpose = C := by
    simp [C,channelAll,Matrix.transpose_mul,hB',hX.symmetric,Matrix.mul_assoc]
  change (1/2 : ℝ) • (C + C.transpose) = C
  rw [hC,← two_smul ℝ C,smul_smul]
  norm_num

def phaseModes {I J : Type} (f : I → J) : I × Fin 2 → J × Fin 2 := fun q => (f q.1,q.2)

def receiverFirstSeed {N : ℕ} (V : OscillatorCovariance (Fin N ⊕ Fin N)) :
    OscillatorCovariance (Fin N ⊕ Fin N) :=
  V.submatrix (phaseModes (Equiv.sumComm (Fin N) (Fin N))) (phaseModes (Equiv.sumComm (Fin N) (Fin N)))

theorem receiverFirstSeed_valid {N : ℕ}
    (V : OscillatorCovariance (Fin N ⊕ Fin N)) (h : GaussEITomo.IsValidCov V) :
    GaussEITomo.IsValidCov (receiverFirstSeed V) :=
  valid_covariance_subsystem (Equiv.sumComm _ _).toEmbedding V h


end GaussRepeaterNoGo.OperatorFactor
open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorCovariance OscillatorKernel oscillatorCharacteristic)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open GaussEITomo (IsValidCov IsSymplectic)

namespace GaussRepeaterNoGo.OperatorFactor

def swapProbeQuadratures (N : ℕ) :
    ((Fin N ⊕ Fin N) × Fin 2) ≃ ((Fin N ⊕ Fin N) × Fin 2) :=
  Equiv.prodCongr (Equiv.sumComm (Fin N) (Fin N)) (Equiv.refl (Fin 2))

private theorem swapProbeQuadratures_involutive (N : ℕ) :
    Function.Involutive (swapProbeQuadratures N) := by
  rintro ⟨i,k⟩
  cases i <;> rfl

private theorem swap_reference_channel {N : ℕ}
    (L B : OscillatorCovariance (Fin N)) (W : OscillatorCovariance (Fin N ⊕ Fin N)) :
    receiverFirstSeed (channelAll (referenceBlock L (1 : OscillatorCovariance (Fin N)))
      (referenceBlock B (0 : OscillatorCovariance (Fin N))) W) =
      channelQCM L B (receiverFirstSeed W) := by
  let g := swapProbeQuadratures N
  have hL : (referenceBlock L (1 : OscillatorCovariance (Fin N))).submatrix g g = liftB L := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have hB : (referenceBlock B (0 : OscillatorCovariance (Fin N))).submatrix g g =
      dsum (0 : OscillatorCovariance (Fin N)) B := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rcases i with i | i <;> rcases j with j | j <;> rfl
  let L' := referenceBlock L (1 : OscillatorCovariance (Fin N))
  let B' := referenceBlock B (0 : OscillatorCovariance (Fin N))
  change (L' * W * L'.transpose + B').submatrix g g = _
  rw [show (L' * W * L'.transpose + B').submatrix g g =
      (L' * W * L'.transpose).submatrix g g + B'.submatrix g g by rfl,
    Matrix.submatrix_mul _ _ _ g _ g.bijective, Matrix.submatrix_mul _ _ _ g _ g.bijective,
    ← Matrix.transpose_submatrix, hL,hB]
  rfl

private theorem swap_reference_mean {N : ℕ}
    (L : OscillatorCovariance (Fin N)) (m : (Fin N ⊕ Fin N) × Fin 2 → ℝ)
    (d : Fin N × Fin 2 → ℝ) :
    ((referenceBlock L (1 : OscillatorCovariance (Fin N))) *ᵥ m + phaseJoin d 0) ∘ swapProbeQuadratures N =
      liftB L *ᵥ (m ∘ swapProbeQuadratures N) + embedB d := by
  let g := swapProbeQuadratures N
  let L' := referenceBlock L (1 : OscillatorCovariance (Fin N))
  have hL : L'.submatrix g g = liftB L := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have hm : (L' *ᵥ m) ∘ g = liftB L *ᵥ (m ∘ g) := by
    rw [← hL]
    funext a
    simp only [Matrix.mulVec,dotProduct,Function.comp_apply,Matrix.submatrix_apply]
    exact (g.sum_comp (fun b => L' (g a) b * m b)).symm
  ext ⟨i,a⟩
  have hma := congrFun hm (i,a)
  change (L' *ᵥ m) (g (i,a)) + phaseJoin d 0 (g (i,a)) =
    (liftB L *ᵥ (m ∘ g)) (i,a) + embedB d (i,a)
  change (L' *ᵥ m) (g (i,a)) = (liftB L *ᵥ (m ∘ g)) (i,a) at hma
  rw [hma]
  cases i <;> rfl

private theorem receiverFirstSeed_injective {N : ℕ} :
    Function.Injective (receiverFirstSeed (N := N)) := by
  intro V W h
  let g := swapProbeQuadratures N
  ext i j
  have he := congrFun (congrFun h (g i)) (g j)
  change V (g (g i)) (g (g j)) = W (g (g i)) (g (g j)) at he
  rw [show g (g i) = i from swapProbeQuadratures_involutive N i,
    show g (g j) = j from swapProbeQuadratures_involutive N j] at he
  exact he

/-- Fractional extendibility of a Gaussian branch yields an operator-level
factor through the pure-loss channel, once the Gaussian covariance and
symplectic realizations are supplied. -/
theorem gaussian_branch_pure_loss_factor {N : ℕ}
    (WN : WeylKernelAction (Fin N)) (WNN : WeylKernelAction (Fin N ⊕ Fin N))
    (hExt : ∀ {n : ℕ} (ρ σ : State (Occupation (Fin n))),
      (∀ z, oscillatorCharacteristic ρ.coefficients z = oscillatorCharacteristic σ.coefficients z) →
      ρ.coefficients = σ.coefficients)
    (hState : ∀ V : OscillatorCovariance (Fin N ⊕ Fin N), IsValidCov V →
      ∀ m : (Fin N ⊕ Fin N) × Fin 2 → ℝ, ∃ σ : State (Occupation (Fin N) × Occupation (Fin N)),
        ∀ z, oscillatorCharacteristic (joinedKernel σ.coefficients) z = gaussianWeylProfile V m z)
    (hUnitary : ∀ S : OscillatorCovariance (Fin N), IsSymplectic S →
      ∀ δ : Fin N × Fin 2 → ℝ, ∃ T : OscillatorKernel (Fin N) → OscillatorKernel (Fin N),
        IsGaussianChannel S 0 δ T)
    {η : ℝ} (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsPureLoss N η A)
    {X : Matrix (Occupation (Fin N) × Occupation (Fin N)) (Occupation (Fin N) × Occupation (Fin N)) ℂ}
    (hX : JointGaussianData X)
    (hDecomp : ∃ (V : OscillatorCovariance (Fin N ⊕ Fin N))
      (m : (Fin N ⊕ Fin N) × Fin 2 → ℝ)
      (S : OscillatorCovariance (Fin N)) (δ : Fin N × Fin 2 → ℝ),
      IsValidCov V ∧ IsSymplectic S ∧
      receiverFirstSeed hX.covariance = liftB S * attenB η V * (liftB S).transpose ∧
      hX.mean ∘ swapProbeQuadratures N =
        (liftB S) *ᵥ ((liftB (Real.sqrt η • (1 : OscillatorCovariance (Fin N)))) *ᵥ m) + embedB δ) :
    ∃ (σ : State (Occupation (Fin N) × Occupation (Fin N))) (T : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)),
      QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClassChannel T ∧
      X = tensorApply T (tensorApply A ((hX.mass : ℂ) • σ.coefficients)) := by
  obtain ⟨V,m,S,δ,hV,hS,hCut,hMean⟩ := hDecomp
  let g := swapProbeQuadratures N
  obtain ⟨σ,hσ⟩ := hState (receiverFirstSeed V) (receiverFirstSeed_valid V hV) (m ∘ g)
  obtain ⟨T,hT⟩ := hUnitary S hS δ
  let Z := (hX.mass : ℂ) • σ.coefficients
  let hZ : JointGaussianData Z :=
    ⟨hX.mass,hX.mass_pos,σ,receiverFirstSeed V,m ∘ g,
      by unfold receiverFirstSeed; rw [Matrix.transpose_submatrix,hV.1],rfl,hσ⟩
  let L := (Real.sqrt η • (1 : OscillatorCovariance (Fin N)))
  let B := ((1-η) • (1 : OscillatorCovariance (Fin N)))
  have hA' : IsGaussianChannel L B 0 A := hA
  let hBefore := gaussian_reference_branch_channel WN WN WN WNN WNN L B 0 A hA' hZ
  let hAfter := gaussian_reference_branch_channel WN WN WN WNN WNN S 0 δ T hT hBefore
  have hBeforeV := gaussian_reference_channel_covariance_exact WN WN WN WNN WNN L B 0 A hA'
    (by simp [B,Matrix.transpose_smul]) hZ
  have hAfterV := gaussian_reference_channel_covariance_exact WN WN WN WNN WNN S 0 δ T hT
    Matrix.transpose_zero hBefore
  refine ⟨σ,T,hT.1,?_⟩
  apply jointGaussian_data_eq_of_profile hExt hX hAfter rfl
  · apply receiverFirstSeed_injective
    rw [hAfterV,swap_reference_channel,hBeforeV,swap_reference_channel]
    rw [hCut]
    have hh : receiverFirstSeed hZ.covariance = V := by
      ext i j
      change V (g (g i)) (g (g j)) = V i j
      rw [swapProbeQuadratures_involutive,swapProbeQuadratures_involutive]
    rw [hh]
    have hL : (liftB L : OscillatorCovariance (Fin N ⊕ Fin N)).transpose = liftB L := by
      ext ⟨i,a⟩ ⟨j,b⟩
      rcases i with i | i <;> rcases j with j | j <;>
        simp [L,liftB,dsum,Matrix.one_apply,Prod.mk.injEq,eq_comm]
    have hzero : dsum (0 : OscillatorCovariance (Fin N)) (0 : OscillatorCovariance (Fin N)) = 0 := by
      ext ⟨i,a⟩ ⟨j,b⟩
      cases i <;> cases j <;> rfl
    simp [channelQCM,attenB,L,B,liftB,add_zero,hzero] at hL ⊢
    rw [hL]
  · apply (Function.Surjective.injective_comp_right (swapProbeQuadratures_involutive N).surjective)
    change hX.mean ∘ swapProbeQuadratures N = hAfter.mean ∘ swapProbeQuadratures N
    rw [hMean]
    change _ = ((referenceBlock S (1 : OscillatorCovariance (Fin N))) *ᵥ hBefore.mean + phaseJoin δ 0) ∘ g
    rw [swap_reference_mean]
    change _ = liftB S *ᵥ (((referenceBlock L (1 : OscillatorCovariance (Fin N))) *ᵥ hZ.mean + phaseJoin 0 0) ∘ g)
      + embedB δ
    rw [swap_reference_mean]
    have hh : hZ.mean ∘ g = m := funext fun i => congrArg m (swapProbeQuadratures_involutive N i)
    rw [hh]
    have hz : embedB (A := Fin N) (0 : Fin N × Fin 2 → ℝ) = 0 := by
      funext ⟨i,k⟩
      cases i <;> rfl
    rw [hz,add_zero,Matrix.mulVec_mulVec]

end GaussRepeaterNoGo.OperatorFactor

open MeasureTheory Matrix Filter
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.OperatorFactor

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


end GaussRepeaterNoGo.OperatorFactor


open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (IsValidCov IsSymplectic)
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov Omega)

namespace GaussRepeaterNoGo.OperatorFactor

private theorem repeater_cplx_mul {m n o : Type} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    cplx (A * B) = cplx A * cplx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem repeater_cplx_apply {m n : Type} (X : Matrix m n ℝ) (i : m) (j : n) :
    cplx X i j = (X i j : ℂ) := rfl

end GaussRepeaterNoGo.OperatorFactor

open scoped Matrix MatrixOrder ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov IsSymplectic Omega)

namespace GaussRepeaterNoGo.OperatorFactor

private theorem repeater_dsum_mul {K : Type} [Semiring K] {A B : Type} [Fintype A] [Fintype B]
    (P Q : Matrix (A × Fin 2) (A × Fin 2) K) (R S : Matrix (B × Fin 2) (B × Fin 2) K) :
    dsum P R * dsum Q S = dsum (P*Q) (R*S) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, dsum]

private theorem repeater_dsum_transpose {K : Type} [Zero K] {A B : Type}
    (P : Matrix (A × Fin 2) (A × Fin 2) K) (Q : Matrix (B × Fin 2) (B × Fin 2) K) :
    (dsum P Q).transpose = dsum P.transpose Q.transpose := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> rfl

private theorem repeater_dsum_one {K : Type} [Zero K] [One K] {A B : Type}
    [DecidableEq A] [DecidableEq B] :
    dsum (1 : Matrix (A × Fin 2) (A × Fin 2) K) (1 : Matrix (B × Fin 2) (B × Fin 2) K) = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, Matrix.one_apply, Prod.ext_iff]

private theorem repeater_omega_dsum {A B : Type} [DecidableEq A] [DecidableEq B] :
    Omega (A ⊕ B) = dsum (Omega A) (Omega B) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [Omega, dsum]

private theorem repeater_omega_skew {B : Type} [DecidableEq B] :
    (Omega B).transpose = -Omega B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have hidx : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
    by_cases h : i = j <;> simp [Omega, h, eq_comm]

private theorem repeater_omega_sq {B : Type} [Fintype B] [DecidableEq B] :
    Omega B * Omega B = -1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  have hidx : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Omega, Matrix.one_apply, Prod.ext_iff,
      ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq] <;> split_ifs <;> simp_all

private theorem repeater_posValid {I : Type} [Fintype I] [DecidableEq I]
    (V : OscillatorCovariance I) (hV : (cplx V - Complex.I • cplx (Omega I)).PosSemidef) :
    IsValidCov V := by
  have hHerm := hV.isHermitian
  have hVt : V.transpose = V := by
    ext i j
    have h := congrArg (fun M : Matrix (I × Fin 2) (I × Fin 2) ℂ => (M i j).re) hHerm
    simpa [Matrix.conjTranspose_apply, Complex.star_def, repeater_cplx_apply, Complex.mul_re] using h
  refine ⟨hVt, ?_⟩
  have h := hV.transpose
  have he : (cplx V - Complex.I • cplx (Omega I)).transpose =
      cplx V + Complex.I • cplx (Omega I) := by
    ext i j
    have h1 := congrArg (fun T : OscillatorCovariance I => T i j) hVt
    have h2 := congrArg (fun T : OscillatorCovariance I => T i j) (repeater_omega_skew (B := I))
    change V j i = V i j at h1
    change Omega I j i = -Omega I i j at h2
    simp [repeater_cplx_apply, h1, h2]
  rw [he] at h
  exact h

private theorem repeater_cplx_neg {m n : Type} (V : Matrix m n ℝ) :
    cplx (-V) = -cplx V := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_cplx_transpose {m n : Type} (V : Matrix m n ℝ) :
    cplx V.transpose = (cplx V)ᴴ := by
  ext i j
  simp [repeater_cplx_apply, Matrix.conjTranspose_apply, Complex.star_def]

private theorem repeater_cplx_one {m : Type} [DecidableEq m] :
    cplx (1 : Matrix m m ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [repeater_cplx_apply, Matrix.one_apply, h]

private theorem repeater_cplx_dsum {A B : Type}
    (P : Matrix (A × Fin 2) (A × Fin 2) ℝ) (Q : Matrix (B × Fin 2) (B × Fin 2) ℝ) :
    cplx (dsum P Q) = dsum (cplx P) (cplx Q) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, repeater_cplx_apply]

private theorem repeater_cplx_scale {m n : Type} (c : ℝ) (V : Matrix m n ℝ) :
    cplx (c • V) = (c : ℂ) • cplx V := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_cplx_sub {m n : Type} (P Q : Matrix m n ℝ) :
    cplx (P-Q) = cplx P - cplx Q := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_dsum_pos {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (Q : Matrix (B × Fin 2) (B × Fin 2) ℂ) (hQ : Q.PosSemidef) :
    (dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ) Q).PosSemidef := by
  let J : Matrix ((A ⊕ B) × Fin 2) (B × Fin 2) ℂ := fun i j =>
    match i.1 with
    | .inl _ => 0
    | .inr b => (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) (b,i.2) j
  have hin (i : (A ⊕ B) × Fin 2) (j : B × Fin 2) :
      (J * Q) i j = match i.1 with | .inl _ => 0 | .inr b => Q (b,i.2) j := by
    obtain ⟨i,k⟩ := i
    rw [Matrix.mul_apply]
    rcases i <;> simp [J, Matrix.one_apply, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have h := hQ.mul_mul_conjTranspose_same J
  convert h using 1
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  simp only [hin, Matrix.conjTranspose_apply]
  rcases i <;> rcases j <;>
    simp [J, dsum, Matrix.one_apply, mul_ite, apply_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

end GaussRepeaterNoGo.OperatorFactor

namespace GaussRepeaterNoGo.OperatorFactor

open QAlgorithms.Papers.Independent.Frontier30.P08 in
private theorem repeater_pure_witness {B : Type} [Fintype B] [DecidableEq B]
    (Δ : OscillatorCovariance B) (hΔ : IsValidCov Δ) :
    ∃ S : Matrix (B × Fin 2) (B × Fin 2) ℝ,
      IsSymplectic S ∧ (cplx Δ - cplx (S * S.transpose)).PosSemidef := by
  classical
  cases isEmpty_or_nonempty B
  · refine ⟨1, ?_, ?_⟩
    · unfold IsSymplectic
      simp
    · rw [show cplx Δ - cplx ((1 : OscillatorCovariance B) * (1 : OscillatorCovariance B).transpose) =
        0 from Subsingleton.elim _ _]
      exact Matrix.PosSemidef.zero
  · let n := Fintype.card B
    have hn : 0 < n := Fintype.card_pos
    let eB := Fintype.equivFin B
    let e := Equiv.prodCongr eB (Equiv.refl (Fin 2))
    let Δ₀ : Matrix (QuadratureIndex n) (QuadratureIndex n) ℝ := Δ.submatrix e.symm e.symm
    have hω : (Omega B).submatrix e.symm e.symm = interleavedSymplecticForm n := by
      ext ⟨i,k⟩ ⟨j,l⟩
      have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
        simp [Omega, interleavedSymplecticForm, e, Matrix.submatrix_apply]
    have hΔ₀ : quantumCovariance Δ₀ := by
      have hh := hΔ.2.submatrix e.symm
      unfold quantumCovariance
      rw [← hω]
      exact hh
    have hΔ₀t : Δ₀.transpose = Δ₀ := by
      unfold Δ₀
      rw [Matrix.transpose_submatrix, hΔ.1]
    obtain ⟨_, ν, S₀, hν, hS₀, hD⟩ := (physicality_williamson n hn Δ₀ hΔ₀t).mp hΔ₀
    let S := S₀.submatrix e e
    have hω' : (interleavedSymplecticForm n).submatrix e e = Omega B := by
      rw [← hω]
      ext i j
      simp
    have heq : Δ₀.submatrix e e = Δ := by ext i j; simp [Δ₀]
    refine ⟨S, ?_, ?_⟩
    · unfold IsSymplectic S
      rw [← hω', Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv (e₂ := e),
        Matrix.submatrix_mul_equiv (e₂ := e), hS₀]
    · have hd : (diagonal fun i : QuadratureIndex n => ((ν i.1 - 1 : ℝ) : ℂ)).PosSemidef :=
        Matrix.PosSemidef.diagonal (fun i => (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (hν i.1)))
      have hmat : diagonal (fun i : QuadratureIndex n => ((ν i.1 - 1 : ℝ) : ℂ)) =
          cplx (williamsonDiagonal ν) - 1 := by
        ext i j
        by_cases hh : i = j <;> simp [hh, williamsonDiagonal, repeater_cplx_apply, Matrix.one_apply]
      have hh0 :
          cplx S₀ * diagonal (fun i : QuadratureIndex n => ((ν i.1 - 1 : ℝ) : ℂ)) * (cplx S₀)ᴴ =
          cplx Δ₀ - cplx (S₀ * S₀.transpose) := by
        rw [hmat, ← repeater_cplx_one, ← repeater_cplx_sub (williamsonDiagonal ν) 1,
          ← repeater_cplx_transpose, ← repeater_cplx_mul S₀,
          ← repeater_cplx_mul, Matrix.mul_sub, Matrix.sub_mul, mul_one, ← hD,
          repeater_cplx_sub]
      have hp := (hd.mul_mul_conjTranspose_same (cplx S₀)).submatrix e
      rw [hh0] at hp
      convert hp using 1
      change cplx Δ - cplx (S * S.transpose) =
        cplx (Δ₀.submatrix e e) - cplx ((S₀ * S₀.transpose).submatrix e e)
      rw [heq, ← Matrix.submatrix_mul_equiv (e₂ := e), ← Matrix.transpose_submatrix]

end GaussRepeaterNoGo.OperatorFactor

namespace GaussRepeaterNoGo
theorem _root_.solution {N : ℕ} {η : ℝ} (hη : 0 < η)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsPureLoss N η A)
    (ρ : State (Occupation (Fin N) × Occupation (Fin N)))
    (V : OscillatorCovariance (Fin N ⊕ Fin N)) (hV : V.transpose = V)
    (d : (Fin N ⊕ Fin N) × Fin 2 → ℝ)
    (hρ : ∀ ξ, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)
        (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)) ξ =
      Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)))
    (hCut : FracExt (V.submatrix
      (fun a : (Fin N ⊕ Fin N) × Fin 2 => (Equiv.sumComm (Fin N) (Fin N) a.1,a.2))
      (fun a : (Fin N ⊕ Fin N) × Fin 2 => (Equiv.sumComm (Fin N) (Fin N) a.1,a.2))) η) :
    ∃ (σ : State (Occupation (Fin N) × Occupation (Fin N)))
      (T : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)),
      IsTraceClassChannel T ∧ ρ.coefficients = tensorApply T (tensorApply A σ.coefficients) := by
  classical
  let initial : OperatorFactor.JointGaussianData ρ.coefficients :=
    ⟨1,zero_lt_one,ρ,V,d,hV,by simp,hρ⟩
  have hZero := fun u v => (BosonicLearn.displacementMatrix_unitary 0 u v).2.1
  have hStar := fun z u v => (BosonicLearn.displacementMatrix_unitary z u v).1
  have hW (I : Type) [Fintype I] : Nonempty (OperatorFactor.WeylKernelAction I) :=
    OperatorFactor.nonempty_weyl_kernel_action hStar hZero
      (fun a b u v => (BosonicLearn.displacementMatrix_prod_mul a b u v).2)
  let WN := (hW (Fin N)).some
  let WNN := (hW (Fin N ⊕ Fin N)).some
  have hState (Z : OscillatorCovariance (Fin N ⊕ Fin N)) (hZ : GaussEITomo.IsValidCov Z)
      (μ : (Fin N ⊕ Fin N) × Fin 2 → ℝ) :
      ∃ σ : State (Occupation (Fin N) × Occupation (Fin N)), ∀ z,
        oscillatorCharacteristic (OperatorFactor.joinedKernel σ.coefficients) z =
          OperatorFactor.gaussianWeylProfile Z μ z := by
    obtain ⟨L,hL,hD⟩ := OperatorFactor.repeater_pure_witness Z hZ
    have hProfile {n : ℕ} (σ : State (Occupation (Fin n))) (m : OperatorFactor.GroupPhase n → ℝ)
        (S : Matrix (OperatorFactor.GroupPhase n) (OperatorFactor.GroupPhase n) ℝ)
        (hσ : BosonicLearn.IsGaussianState σ m S) (z : Fin n × Fin 2 → ℝ) :
        oscillatorCharacteristic σ.coefficients z = OperatorFactor.gaussianWeylProfile
          (fun i j => 2 * S ((OperatorFactor.groupedCoordinates (Equiv.refl _)).symm i)
            ((OperatorFactor.groupedCoordinates (Equiv.refl _)).symm j))
          (m ∘ (OperatorFactor.groupedCoordinates (Equiv.refl _)).symm) z := by
      let e (a : Fin n × Fin 2) : OperatorFactor.GroupPhase n :=
        if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1
      let W : OscillatorCovariance (Fin n) := fun i j => 2 * S (e i) (e j)
      let d := m ∘ e
      have h := hσ.2 z
      change oscillatorCharacteristic σ.coefficients z =
        OperatorFactor.gaussianWeylProfile W d z
      rw [h]
      unfold OperatorFactor.gaussianWeylProfile
      congr 1
      have hv : QAlgorithms.Papers.Independent.Support50.P14.varianceForm W z = z ⬝ᵥ (W *ᵥ z) := by
        simp only [QAlgorithms.Papers.Independent.Support50.P14.varianceForm,
          dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]
      have hm : QAlgorithms.Papers.Independent.Support50.P14.meanForm d z = d ⬝ᵥ z := by
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      change ((-QAlgorithms.Papers.Independent.Support50.P14.varianceForm W z / 4 : ℝ) : ℂ) +
        Complex.I * ((QAlgorithms.Papers.Independent.Support50.P14.meanForm d z : ℝ) : ℂ) = _
      rw [hv,hm]
      push_cast
      ring
    obtain ⟨τ,hτ⟩ := OperatorFactor.gaussian_profile_realization
      (fun {_} => BosonicLearn.IsGaussianState)
      (fun S hS hs => by
        obtain ⟨σ,hσ,_⟩ := BosonicResources.pure_covariance_realization S hS hs
        exact ⟨σ,hσ⟩)
      (fun σ S hs m W hW => BosonicLearn.gaussianState_exists_of_le σ 0 S hs m W hW) @hProfile Z μ L hL hD
    let f := Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ
    refine ⟨⟨τ.coefficients.submatrix f.symm f.symm,OperatorFactor.reindex_density τ.density f.symm⟩,?_⟩
    have he : OperatorFactor.joinedKernel (τ.coefficients.submatrix f.symm f.symm) = τ.coefficients := by
      ext i j
      change τ.coefficients (f.symm (f i)) (f.symm (f j)) = _
      simp
    simpa only [he] using hτ
  have hUnitary (S : OscillatorCovariance (Fin N)) (hS : GaussEITomo.IsSymplectic S)
      (δ : Fin N × Fin 2 → ℝ) :
      ∃ T : OscillatorKernel (Fin N) → OscillatorKernel (Fin N), IsGaussianChannel S 0 δ T := by
    obtain ⟨V,hV,hS'⟩ := symplectic_weyl_isometric_realization N
    refine OperatorFactor.symplectic_gaussian_channel WN V hV ?_ hS' S hS δ
    obtain ⟨W,hAction,_,hMul⟩ :=
      OperatorFactor.product_displacement_weyl_action_core (I := Fin N)
        hStar hZero (fun a b u v => (BosonicLearn.displacementMatrix_prod_mul a b u v).2)
    have he (a) (x) : V a x = W a x := by
      ext i
      exact (hV a x i).unique (hAction a x i)
    intro a b x
    simp only [he,hMul]
  obtain ⟨σ,T,hT,he⟩ := OperatorFactor.gaussian_branch_pure_loss_factor WN WNN
    (fun τ σ h => BosonicLearn.state_ext_characteristic τ σ h) hState hUnitary A hA initial
    (lemma_5 η hη _ _ hCut)
  exact ⟨σ,T,hT,by simpa [initial] using he⟩

end GaussRepeaterNoGo
