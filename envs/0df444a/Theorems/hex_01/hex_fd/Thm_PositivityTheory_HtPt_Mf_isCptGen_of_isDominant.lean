-- Prove2me | Theorems.hex_01.hex_fd.Thm_PositivityTheory_HtPt_Mf_isCptGen_of_isDominant
-- name    : PositivityTheory.HtPt.Mf.isCptGen_of_isDominant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:48:24.879633+00:00
-- url     : https://prove2.me/theorems/01fd9902-60fc-5902-a55b-739dc5472e0e
-- title:
--   Mf: is Cpt Gen of is Dominant
-- statement:
--   The Mf construction uses the is Cpt Gen of is Dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MfCoords.lean#L343-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MfCoords.lean#L343-L370

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsClopenSpecializationsGenPt
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EssFiniteTypeOfFiniteDimensional
import Definitions.hex_43.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfBase
import Definitions.hex_5c.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem PositivityTheory.HtPt.Mf.isCptGen_of_isDominant (ξ : Sp Ω ⟶ X) [IsDominant ξ] [IsReduced X]
    (h : Function.Bijective (Scheme.stalkClosedPointTo ξ).hom) : IsCptGen ξ := by sorry
