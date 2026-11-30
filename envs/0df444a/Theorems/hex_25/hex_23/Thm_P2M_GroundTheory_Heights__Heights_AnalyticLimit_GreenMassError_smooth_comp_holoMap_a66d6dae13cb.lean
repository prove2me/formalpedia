-- Prove2me | Theorems.hex_25.hex_23.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_smooth_comp_holoMap_a66d6dae13cb
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_smooth_comp_holoMap_a66d6dae13cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:32.378956+00:00
-- url     : https://prove2.me/theorems/252303a0-b071-59e9-afb1-0d71f7172f6b
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error smooth comp holo Map a66d6dae13cb: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error smooth comp holo Map a66d6dae
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error smooth comp holo Map a66d6dae13cb construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error smooth comp holo Map a66d6dae13cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L63-L69

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_smooth_comp_holoMap_a66d6dae13cb (A : FinHolAtlas e X) (B : FinHolAtlas e' Y) (h : Y → X)
    (hh : HoloMap B A h) {u : X → ℝ} (hu : A.Smooth u) : B.Smooth (u ∘ h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassError».«smooth_comp_holoMap» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_smooth_comp_holoMap_a66d6dae13cb
