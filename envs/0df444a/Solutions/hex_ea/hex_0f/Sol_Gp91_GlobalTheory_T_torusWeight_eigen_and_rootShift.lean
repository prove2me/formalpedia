-- Prove2me | solution 1 for Gp91.GlobalTheory.T.torusWeight_eigen_and_rootShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:09:53.508769+00:00
-- url     : https://prove2.me/submissions/add8feed-975e-4305-9da7-a48d1987eaec

import Mathlib
import Definitions.hex_16.hex_07.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TorusWeightEigenAndRootShift
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_41.hex_a6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TorusWeightEigenAndRootShiftStatement
import Theorems.hex_dd.hex_3c.Thm_Gp91_GlobalTheory_TorusWeight_torus_weight_action


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace Gp91
namespace _root_.Gp91.GlobalTheory.T
theorem _root_.solution : PI.KFinSmooth → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (R : Rep k r), R.IsDG ε mu → ∀ (Q : Mx k r) (E : (Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ R.smSub)), PI.UpqRep.IsCayleyU k r ε Q → R.IsE Q E → ∀ (ν : Fin (2 * r + k + 1) → ℝ) (v : R.smSub), PI.UpqRep.IsWtOn (PI.UpqRep.Kset ε) (fun g => R.σ (Q⁻¹ * g * Q)) ν (v : R.H) → Formalism.REAL.IsWeight E ν v ∧ ∀ a b, PI.UpqRep.IsWtOn (PI.UpqRep.Kset ε) (fun g => R.σ (Q⁻¹ * g * Q)) (ν + PI.UpqRep.root a b) ((E a b v : R.smSub) : R.H) := by
  first | exact @GlobalTheory.TorusWeight.torus_weight_action | exact GlobalTheory.TorusWeight.torus_weight_action | (intros; apply GlobalTheory.TorusWeight.torus_weight_action <;> assumption)
end _root_.Gp91.GlobalTheory.T
end Gp91
