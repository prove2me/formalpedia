-- Prove2me | Theorems.hex_2b.hex_11.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_abs_gap_le_7b8be87e60d7
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_abs_gap_le_7b8be87e60d7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:34.23326+00:00
-- url     : https://prove2.me/theorems/2b11beb2-7a1d-5990-b149-8abe760c459b
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error abs gap le 7b8be87e60d7: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error abs gap le 7b8be87e60d7
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error abs gap le 7b8be87e60d7 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error abs gap le 7b8be87e60d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L121-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L121-L161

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
variable {D : ℕ} {W : Type} [TopologicalSpace W]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_abs_gap_le_7b8be87e60d7 (S : UIData D W) (a : ℕ) (ha : a < D + 1) {t₀ t : ℝ} (ht : 0 < t)
    (htt : t ≤ t₀) (h0 : S.ell₀ ≤ ell t₀) (he : Real.exp 1 ≤ ell t₀) {x : W} (hx : x ∈ S.Yo) :
    |S.gap a ha t₀ t x| ≤
      |S.C₁| * (tail S.Yo S.r (ell t₀)).indicator (fun y => Real.log (S.r y)) x +
        nearBound S.C t₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassError».«abs_gap_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_abs_gap_le_7b8be87e60d7
