-- Prove2me | Theorems.hex_45.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_OrIso_exists_scale
-- name    : GlobalTheory.CompanionTheory.Ar.OrIso.exists_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:56:47.376767+00:00
-- url     : https://prove2.me/theorems/45b755b7-8875-5697-9066-b3b045925d78
-- title:
--   Or Iso: exists scale
-- statement:
--   The Or Iso construction uses the exists scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootOriginHeightComparisonThree.lean#L147-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootOriginHeightComparisonThree.lean#L147-L171

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
import Definitions.hex_7a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareSecondStatement
import Definitions.hex_6c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareFirstStatement
import Definitions.hex_74.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginPointCompareStatement
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsDenseNonvanishingStatement
import Definitions.hex_0c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsUnitValues
import Definitions.hex_21.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BadExists
import Definitions.hex_2a.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginHeightComparisonThree
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_53.hex_fa.Thm_GlobalTheory_Ex_CoordSeries_exists_scale
import Theorems.hex_fe.hex_61.Thm_GlobalTheory_GradedBezoutCount_exists_scale
import Theorems.hex_45.hex_4d.Thm_GlobalTheory_KeyRoot_exists_scale
import Theorems.hex_ac.hex_8c.Thm_GlobalTheory_LocalQuad_FiveVar_exists_scale
import Theorems.hex_55.hex_fe.Thm_GlobalTheory_ResidueSpanScale_exists_scale
import Theorems.hex_2d.hex_fd.Thm_GlobalTheory_RigidGeneric_exists_scale
import Theorems.hex_69.hex_f9.Thm_GlobalTheory_SymLiftOdd_exists_scale
import Theorems.hex_bb.hex_95.Thm_GlobalTheory_ThetaValueIdentityCompare_exists_scale
import Theorems.hex_13.hex_60.Thm_GlobalTheory_TorsionTranslate_exists_scale
import Theorems.hex_49.hex_f6.Thm_GlobalTheory_ZH_TestVal_exists_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrIso
variable {K' K : Type} [Fintype K'] [Fintype K] {ι : K' → Type} [∀ k, Fintype (ι k)]
  {J : K → Type} [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.OrIso.exists_scale {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) {f : MRing ι}
    (hf : f ∉ mCoordIdeal y) : ∃ c : K' → ℕ, (∀ k, c k ≠ 0) ∧ aeval y (scaleForm c f) ≠ 0 := by sorry
