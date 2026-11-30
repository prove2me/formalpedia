-- Prove2me | solution 1 for GlobalTheory.FinTranslate.symplOH_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T01:47:26.132344+00:00
-- url     : https://prove2.me/submissions/8008a0da-3c32-472d-a8de-8973c47de0c3

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinTranslate
open GlobalTheory.DualPairCheck
variable {D : D7}
variable (S T : HSp D)
theorem hO_herm_aux (D : D7) (S T : HSp D) (x y : WO S T) : cA D (hO S T x y) = hO S T y x := by
  have hσs : ∀ e : D.host.E, D.sp.cm.sig e = star e := fun e => rfl
  have hstar : ∀ (W : HSp D) (i j : Fin W.rank), star (W.gram i j) = W.gram j i := by
    intro W i j; exact LinearMap.isSymm_def.1 W.herm (W.frame i) (W.frame j)
  have hG : ∀ (W : HSp D), W.gramᴴ = W.gram := by
    intro W; ext i j; rw [Matrix.conjTranspose_apply, hstar]
  have hinv : ∀ (W : HSp D) (i j : Fin W.rank), star (W.gram⁻¹ i j) = W.gram⁻¹ j i := by
    intro W i j
    have h : (W.gram⁻¹)ᴴ = W.gram⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hG]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h j) i
  have hinc : ∀ e, cA D (incA D e) = incA D (star e) := by
    intro e; simp [cA, incA, sigR, inclR, hσs]
  have hinv2 : ∀ z, cA D (cA D z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r e => simp [cA, sigR, hσs]
    | add x y hx hy => simp only [map_add, hx, hy]
  have e1 : cA D (hO S T x y) =
      ∑ a, ∑ b, ∑ c, ∑ d, incA D (S.gram⁻¹ b a) * y c b * incA D (T.gram d c) * cA D (x d a) := by
    simp only [hO, map_sum, map_mul, hinc, hinv2, hinv, hstar]
  rw [e1, hO, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem cA_incA_aux (D : D7) (e : D.host.E) : cA D (incA D e) = incA D (star e) := by
  have hσs : ∀ e : D.host.E, D.sp.cm.sig e = star e := fun e => rfl
  simp [cA, incA, sigR, inclR, hσs]

theorem star_sqd_aux (D : D7) : star D.host.sqrtMinusD = -D.host.sqrtMinusD := by
  haveI : IsCMField D.host.E := D.host.isCMField_hostE
  apply D.host.φ₀.injective
  have h := D.host.φ₀_mem
  simp only [Formalism.HC.HostRaw.cmType, Set.mem_setOf_eq] at h
  rw [map_neg]
  show D.host.φ₀ (IsCMField.complexConj D.host.E D.host.sqrtMinusD) = -(D.host.φ₀ D.host.sqrtMinusD)
  rw [IsCMField.complexEmbedding_complexConj]
  have h' : D.host.φ₀ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := h
  rw [h']
  simp [Complex.conj_ofReal]

theorem star_xi0_aux (D : D7) : star D.host.xi0 = -D.host.xi0 := by
  simp only [Formalism.BasicNotions.Host.xi0, star_neg, star_div₀, star_one, star_mul', star_natCast, star_sqd_aux]
  rw [mul_neg, div_neg]

/-- `cA D` as an `AF`-algebra equivalence. -/
noncomputable def cAeq_aux (D : D7) : AE D ≃ₐ[AF D.host.F] AE D :=
  AlgEquiv.ofAlgHom (Algebra.TensorProduct.map (AlgHom.id (AF D.host.F) (AF D.host.F)) D.sp.cm.sig)
    (Algebra.TensorProduct.map (AlgHom.id (AF D.host.F) (AF D.host.F)) D.sp.cm.sig)
    (by ext; simp [show ∀ e : D.host.E, D.sp.cm.sig e = star e from fun e => rfl])
    (by ext; simp [show ∀ e : D.host.E, D.sp.cm.sig e = star e from fun e => rfl])

theorem cAeq_apply_aux (D : D7) (z : AE D) : cAeq_aux D z = cA D z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp [cAeq_aux, cA, sigR]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem trace_cA_aux (D : D7) (z : AE D) :
    Algebra.trace (AF D.host.F) (AE D) (cA D z) = Algebra.trace (AF D.host.F) (AE D) z := by
  rw [← cAeq_apply_aux, Algebra.trace_eq_of_algEquiv]

theorem symplO_skew_aux (D : D7) (S T : HSp D) (x y : WO S T) : symplO S T y x = -symplO S T x y := by
  unfold symplO
  rw [← hO_herm_aux D S T x y]
  have hx : incA D D.host.xi0 = cA D (incA D (-D.host.xi0)) := by
    rw [cA_incA_aux, star_neg, star_xi0_aux, neg_neg]
  conv_lhs => rw [hx, ← map_mul, trace_cA_aux, map_neg, neg_mul, map_neg]

theorem cA_algebraMap_aux (D : D7) (c : AF D.host.F) :
    cA D (algebraMap (AF D.host.F) (AE D) c) = algebraMap (AF D.host.F) (AE D) c := by
  simp [cA, sigR, Algebra.TensorProduct.algebraMap_apply]

theorem solution (c : AF D.host.F) (x y : WO S T) : symplOH S T x (c • y) = c * symplOH S T x y := by
  unfold symplOH symplO
  have hh : hO S T x (c • y) = algebraMap (AF D.host.F) (AE D) c * hO S T x y := by
    simp only [hO, Matrix.smul_apply, Algebra.smul_def, map_mul, cA_algebraMap_aux, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have ht : ∀ z : AE D, Algebra.trace (AF D.host.F) (AE D) (algebraMap (AF D.host.F) (AE D) c * z) =
      c * Algebra.trace (AF D.host.F) (AE D) z := by
    intro z; rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hh, mul_left_comm, ht]
  ring

