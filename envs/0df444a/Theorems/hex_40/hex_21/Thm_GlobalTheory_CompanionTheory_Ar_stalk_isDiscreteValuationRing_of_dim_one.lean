-- Prove2me | Theorems.hex_40.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_stalk_isDiscreteValuationRing_of_dim_one
-- name    : GlobalTheory.CompanionTheory.Ar.stalk_isDiscreteValuationRing_of_dim_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:01:18.570155+00:00
-- url     : https://prove2.me/theorems/40214223-53e0-52f3-b657-83bc58b1f25f
-- title:
--   Ar: stalk is Discrete Valuation Ring of dim one
-- statement:
--   The Ar construction uses the stalk is Discrete Valuation Ring of dim one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormalCodimOneStalkDvr.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormalCodimOneStalkDvr.lean#L12-L13

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_45.hex_f5.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_NormalSchemeHeightOneStalkDvr
import Definitions.hex_8f.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCodimOneStalkDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.stalk_isDiscreteValuationRing_of_dim_one : ∀ (X : Scheme.{0}) [IsLocallyNoetherian X], IsNormalScheme X → ∀ p : X, ringKrullDim (X.presheaf.stalk p) = 1 → ∃ _ : IsDomain (X.presheaf.stalk p), IsDiscreteValuationRing (X.presheaf.stalk p) := by sorry
