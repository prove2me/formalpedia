-- Prove2me | Theorems.hex_42.hex_44.Thm_GlobalTheory_FlatClosed_riem_fderiv
-- name    : GlobalTheory.FlatClosed.riem_fderiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:08:48.105759+00:00
-- url     : https://prove2.me/theorems/4244876e-3d92-55f0-b8ba-1873ad46583b
-- title:
--   Flat Closed: riem fderiv
-- statement:
--   The Flat Closed construction uses the riem fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L131-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L131-L148

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
import Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl riem)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (hermMat eval₂ bas IsType Alt delAt dbarAt dz dzb coefwise)
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatClosed
variable {n : ℕ}
variable {g : ℕ}

theorem GlobalTheory.FlatClosed.riem_fderiv {X : V n → Fl g} {v : V n} (hX : ContDiffAt ℝ ∞ X v) (x y : V n) :
    DifferentiableAt ℝ (fun u => riem (fderiv ℝ X u x) (fderiv ℝ X u y)) v ∧
    ∀ w, fderiv ℝ (fun u => riem (fderiv ℝ X u x) (fderiv ℝ X u y)) v w =
      riem (fderiv ℝ (fderiv ℝ X) v w x) (fderiv ℝ X v y) + riem (fderiv ℝ X v x) (fderiv ℝ (fderiv ℝ X) v w y) := by sorry
