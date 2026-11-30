-- Prove2me | solution 1 for WlocSk.AQ.opn_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:17:17.924647+00:00
-- url     : https://prove2.me/submissions/36619079-3a2a-443f-890f-8b789b71e0a7

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses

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
namespace WlocSk.AQ
theorem _root_.solution (A : Mat k r) : opn Aᴴ = opn A := by
  unfold opn
  rw [← Matrix.star_eq_conjTranspose, map_star, norm_star]
end WlocSk.AQ
