-- Prove2me | Theorems.hex_46.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_formNonneg_pullback_95f0e4378312
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_formNonneg_pullback_95f0e4378312
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:29.275232+00:00
-- url     : https://prove2.me/theorems/4629d73c-dbb9-5c99-bd63-ded574c754a0
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error form Nonneg pullback 95f0e4378312: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error form Nonneg pullback 95f0e437
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error form Nonneg pullback 95f0e4378312 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error form Nonneg pullback 95f0e4378312 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L35-L61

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_formNonneg_pullback_95f0e4378312 (A : FinHolAtlas e X) (B : FinHolAtlas e' Y) (h : Y → X)
    (hh : HoloMap B A h) (V : Set X) (P : LocPot X) (hP : IsPotential A P)
    (hnn : FormNonneg A V P) : FormNonneg B (h ⁻¹' V) (P.pullback h hh.1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassError».«formNonneg_pullback» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_formNonneg_pullback_95f0e4378312
