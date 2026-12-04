-- Prove2me | solution 1 for PositivityTheory.RL.Fock.Heis.lam_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:02:52.95211+00:00
-- url     : https://prove2.me/submissions/cb8a2b01-7c21-44d6-b34a-3b4d8155a8a9

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_49.hex_62.Thm_PositivityTheory_RL_Fock_Heis_sum_self_im
import Theorems.hex_9b.hex_15.Thm_PositivityTheory_RL_Fock_Heis_sum_normSq_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L) [FiniteDimensional ℝ V]
namespace PositivityTheory.RL.Fock.Heis
theorem _root_.solution {k : L → ℂ} (h0 : H.v k = 0) (hk : k ≠ 0) : H.lam k (H.v (I • k)) < 0 := by
  have h := H.form k (I • k)
  rw [h0, map_zero, sum_self_im] at h
  linarith [sum_normSq_pos hk]
end PositivityTheory.RL.Fock.Heis
