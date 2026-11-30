-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OrVert.flagStep_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:50:39.104852+00:00
-- url     : https://prove2.me/submissions/578316da-0b6e-4681-843f-9671e7645af3

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_c9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DomBy
import Definitions.hex_aa.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationRingCentreInChartStatement
import Definitions.hex_ea.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareGenericStatement
import Definitions.hex_c7.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareFlagStatement
import Definitions.hex_67.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeEigenProjectorExistsStatement
import Definitions.hex_fa.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagCoefficientRatioIntegralStatement
import Definitions.hex_65.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSpanProjectionBoundStatement
import Definitions.hex_19.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesFlagDegreeStatement
import Definitions.hex_a6.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembershipStatement
import Definitions.hex_4a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogDenominatorBoundPrimesStatement
import Definitions.hex_e0.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapComp
import Theorems.hex_24.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_mem_flagStep_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open Top
variable {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {Li Li₀ : Type} [AddCommGroup Li] [Module Ω Li] [AddCommGroup Li₀] [Module Ω₀ Li₀]
namespace GlobalTheory.CompanionTheory.Ar.OrVert
theorem _root_.solution {i : Ω₀ →+* Ω} {ι : Li₀ →+ Li} (h : ∀ (a : Ω₀) (e : Li₀), ι (a • e) = i a • ι e) {r : ℕ}
    (b c : Fin r → Li₀) (j : ℕ) (hbc : flagStep Ω₀ b j = flagStep Ω₀ c j) :
    flagStep Ω (fun k => ι (b k)) j = flagStep Ω (fun k => ι (c k)) j := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    exact mem_flagStep_map h c j (hbc ▸ Submodule.subset_span ⟨k, hk, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    exact mem_flagStep_map h b j (hbc ▸ Submodule.subset_span ⟨k, hk, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.OrVert
