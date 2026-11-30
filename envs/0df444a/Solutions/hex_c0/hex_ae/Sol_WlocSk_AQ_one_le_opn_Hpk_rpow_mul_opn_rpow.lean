-- Prove2me | solution 1 for WlocSk.AQ.one_le_opn_Hpk_rpow_mul_opn_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:54:07.256461+00:00
-- url     : https://prove2.me/submissions/bf8d5f75-3da6-49d7-9712-65c1f9ca7603

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_9d.hex_d4.Thm_WlocSk_AQ_opn_nonneg
import Theorems.hex_bc.hex_90.Thm_WlocSk_AQ_nilradical_half_sum_nonneg
import Theorems.hex_0a.hex_c4.Thm_WlocSk_AQ_one_le_opn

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
theorem _root_.solution {g : Mat k r} (hg : g ∈ Gr k r) :
    1 ≤ opn (Formalism.QuantumDeterminants.Hpk k r) ^ N1H k r * opn g ^ N1H k r := by
  rw [← Real.mul_rpow (opn_nonneg _) (opn_nonneg _)]
  exact Real.one_le_rpow (one_le_opn hg) nilradical_half_sum_nonneg
end WlocSk.AQ
