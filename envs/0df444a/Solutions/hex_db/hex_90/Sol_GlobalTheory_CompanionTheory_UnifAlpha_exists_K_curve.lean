-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnifAlpha.exists_K_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:07:18.695485+00:00
-- url     : https://prove2.me/submissions/f0959497-05df-4014-b0f3-87d9dcb03cda

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_CasOfCapelliVec
import Definitions.hex_76.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
import Definitions.hex_c5.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchLieDerivativeExists
import Definitions.hex_d0.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSpanFiniteDimStable
import Definitions.hex_dc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOperatorEqCasimirSum
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirMemCenterEnveloping
import Definitions.hex_dc.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMonicAevalMemOfLeSup
import Definitions.hex_d9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AveragePreservesKFiniteness
import Definitions.hex_af.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFinite
import Definitions.hex_9a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMonicAevalAddOfKill
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_48.hex_58.Thm_GlobalTheory_CompanionTheory_HCRep_exists_skew_curve
import Theorems.hex_26.hex_54.Thm_GlobalTheory_CuspRep_hasDerivAt_curve
import Theorems.hex_ea.hex_b9.Thm_GlobalTheory_FrameHeight_EntryBd_conjTranspose
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_5c.hex_03.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_archSkew
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction MeasureTheory PositivityTheory.Affgl
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnifAlpha
open AutomorphicForm GlobalTheory.CompanionTheory.ArchSmooth GlobalTheory.CompanionTheory.HCRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.UnifAlpha
theorem _root_.solution (Z : (isExpLieAlgebra E a).lieSubalgebra) (hZ : Z ∈ archSkew E a) :
    ∃ κ : ℝ → Kinf E a, ∀ (φ : Sm E a) (g : GA E a) (k : Kinf E a),
      HasDerivAt (fun t => evK g φ (k * κ t)) (evK g (liB Z φ) k) 0 := by
  let S : Matrix (Fin a) (Fin a) (Cinf E) := Matrix.of (mMap E a (Z : ArchMatrix E a))
  have hS : S.conjTranspose = -S := by
    ext i j w
    have h := congrFun (congrFun (mem_archSkew.1 hZ) i) j
    have h2 := congrFun (congrArg Prod.snd h) ⟨w, IsTotallyComplex.isComplex w⟩
    exact h2
  obtain ⟨c, h0, hc, hu⟩ := exists_skew_curve S
  refine ⟨fun t => ⟨(c t).val, hu hS t⟩, fun φ g k => ?_⟩
  have hd := hasDerivAt_curve φ (g * infGL E a (Unitary.toUnits k)) c (toL S) h0 hc
  have e : ∀ t, evK g φ (k * ⟨(c t).val, hu hS t⟩) =
      φ.1 (g * infGL E a (Unitary.toUnits k) * infGL E a (c t)) := by
    intro t
    have e1 : Unitary.toUnits (⟨(c t).val, hu hS t⟩ : Kinf E a) = c t := Units.ext rfl
    change φ.1 (g * infGL E a (Unitary.toUnits (k * ⟨(c t).val, hu hS t⟩))) = _
    rw [map_mul, e1, map_mul, mul_assoc]
  simp_rw [e]
  exact hd
end GlobalTheory.CompanionTheory.UnifAlpha
