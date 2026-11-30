-- Prove2me | Theorems.hex_32.hex_45.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Giv_SecPot_holoOn_continuousOn__074402f80301
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Giv_SecPot_holoOn_continuousOn__074402f80301
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:26:50.896054+00:00
-- url     : https://prove2.me/theorems/3245271b-dbde-5b88-98c3-9f8895709209
-- title:
--   P2 M Global Theory Companion Theory Ar Giv Sec Pot holo On continuous On  074402f80301: P2 M Global Theory Companion Theory Ar Giv Sec Pot holo On continuous On  074402f80301
-- statement:
--   The P2 M Global Theory Companion Theory Ar Giv Sec Pot holo On continuous On  074402f80301 construction uses the P2 M Global Theory Companion Theory Ar Giv Sec Pot holo On continuous On  074402f80301 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicSectionOfPotential.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicSectionOfPotential.lean#L21-L34

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_87.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
open GlobalTheory.CompanionTheory.Ar.Giv.SecPot
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Giv_SecPot_holoOn_continuousOn__074402f80301 {A : FinHolAtlas e X} {W : Set X} {f : X → ℂ} (h : A.HoloOn W f) :
    ContinuousOn f W := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Giv».«SecPot».«holoOn_continuousOn'» := P2M_GlobalTheory_CompanionTheory_Ar_Giv_SecPot_holoOn_continuousOn__074402f80301
