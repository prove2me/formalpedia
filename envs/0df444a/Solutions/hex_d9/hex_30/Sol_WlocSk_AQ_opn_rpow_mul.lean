-- Prove2me | solution 1 for WlocSk.AQ.opn_rpow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:17:22.223339+00:00
-- url     : https://prove2.me/submissions/f261d76a-b2e9-4def-82f0-ab1093ae96af

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_9d.hex_d4.Thm_WlocSk_AQ_opn_nonneg
import Theorems.hex_67.hex_f9.Thm_WlocSk_AQ_opn_mul
import Theorems.hex_bc.hex_90.Thm_WlocSk_AQ_nilradical_half_sum_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
namespace WlocSk.AQ
theorem _root_.solution (a b : Mat k r) : opn (a * b) ^ N1H k r ≤ opn a ^ N1H k r * opn b ^ N1H k r := by
  rw [← Real.mul_rpow (opn_nonneg _) (opn_nonneg _)]
  exact Real.rpow_le_rpow (opn_nonneg _) (opn_mul _ _) nilradical_half_sum_nonneg
end WlocSk.AQ
