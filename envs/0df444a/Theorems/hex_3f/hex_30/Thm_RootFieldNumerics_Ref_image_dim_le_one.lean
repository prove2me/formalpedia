-- Prove2me | Theorems.hex_3f.hex_30.Thm_RootFieldNumerics_Ref_image_dim_le_one
-- name    : RootFieldNumerics.Ref.image_dim_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:44:01.954476+00:00
-- url     : https://prove2.me/theorems/3f30e8c8-9f8f-5df6-9174-9dcea691478c
-- title:
--   Ref: image dim le one
-- statement:
--   The Ref construction uses the image dim le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/GeoNumOneLinear.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/GeoNumOneLinear.lean#L24-L39

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_b3.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ProjDeg
import Definitions.hex_e1.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ProjContract
import Definitions.hex_65.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFnDegRelDeg
import Definitions.hex_01.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_GeoNum
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_8e.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PContractRelDimLe
import Definitions.hex_67.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_FieldNumbersProjectionFormulaDegree
import Definitions.hex_71.hex_94.Def_Development_WeilBound_CoreStatements_FlagImmersions_GeoNumOneLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter.PointVertical

theorem RootFieldNumerics.Ref.image_dim_le_one {K K' : Type} [Fintype K] [Fintype K'] {ι : K → Type} {ι' : K' → Type} [∀ k, Fintype (ι k)]
    [∀ k, Fintype (ι' k)] {κ : K → K'} {v : (Σ k, ι k) → Σ k, ι' k} (hv : IsBlockMap κ v) {F : Type} [Field F]
    {V : Ideal (MRingOver F ι')} (hV : IsProjVarF V 1) {e : ℕ} (he : IsProjVarF (imageVar F v V) e) : e ≤ 1 := by sorry
