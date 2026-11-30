-- Prove2me | solution 1 for PositivityTheory.HtPt.Mc.span_smul_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:38:59.139869+00:00
-- url     : https://prove2.me/submissions/e2c31b44-a73f-49d2-a1f8-0dedd30be3a7

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_56.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_NearMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mc
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
namespace PositivityTheory.HtPt.Mc
theorem _root_.solution {ι : Type} (b : ι → E) {a : Ω} (ha : a ≠ 0) :
    Submodule.span Ω (Set.range fun i => a • b i) = Submodule.span Ω (Set.range b) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have : b i = a⁻¹ • a • b i := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end PositivityTheory.HtPt.Mc
