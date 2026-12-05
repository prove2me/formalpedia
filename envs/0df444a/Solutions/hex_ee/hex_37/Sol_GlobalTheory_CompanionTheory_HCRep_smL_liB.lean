-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HCRep.smL_liB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:17.476058+00:00
-- url     : https://prove2.me/submissions/6d37ec29-24c4-4ad1-9485-8c702f63218d

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_CasOfCapelliVec
import Definitions.hex_76.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
import Theorems.hex_95.hex_4a.Thm_GlobalTheory_CompanionTheory_ArchSmooth_infEmb_eq
import Theorems.hex_85.hex_1f.Thm_GlobalTheory_CompanionTheory_ArchSmooth_sm_mem_archSmooth
import Theorems.hex_39.hex_bd.Thm_GlobalTheory_CompanionTheory_ArchSmooth_toL_toGL
import Theorems.hex_26.hex_54.Thm_GlobalTheory_CuspRep_hasDerivAt_curve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCRep
open AutomorphicForm GlobalTheory.CompanionTheory.ArchSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem solution (X : (isExpLieAlgebra E a).lieSubalgebra) (ψ : Sm E a) :
    smL E a (liB X ψ) = uAction (UniversalEnvelopingAlgebra.ι ℝ X) (smL E a ψ) := by
  apply Subtype.ext
  funext g
  rw [uAction_ι_apply]
  change lieD (mMap E a (X : ArchMatrix E a)) ψ.1 g = _
  have h1 := (isExpLieAlgebra E a).hasDerivAt_rightDeriv (sm_mem_archSmooth E a ψ g)
    ((isExpLieAlgebra E a).ofLie X) 1
  let L : ArchMatrix E a →L[ℝ] Lie E a := LinearMap.toContinuousLinearMap (mMap E a)
  have hc : HasDerivAt (fun t : ℝ => toL (toGL E a ((isExpLieAlgebra E a).expG
      (t • (isExpLieAlgebra E a).ofLie X))).val) (mMap E a (X : ArchMatrix E a)) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (X : ArchMatrix E a)))
        (NormedSpace.exp ((0 : ℝ) • (X : ArchMatrix E a)) * (X : ArchMatrix E a)) 0 :=
      hasDerivAt_exp_smul_const (X : ArchMatrix E a) (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h3
    have h4 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact toL_toGL E a _
  have h0 : toGL E a ((isExpLieAlgebra E a).expG ((0 : ℝ) • (isExpLieAlgebra E a).ofLie X)) = 1 := by
    simp [toGL]
  have h2 := hasDerivAt_curve ψ g (fun t => toGL E a ((isExpLieAlgebra E a).expG
      (t • (isExpLieAlgebra E a).ofLie X))) (mMap E a (X : ArchMatrix E a)) h0 hc
  refine h2.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  simp only [archSlice_apply, one_mul, infEmb_eq]
