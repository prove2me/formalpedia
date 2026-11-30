-- Prove2me | solution 1 for WlocSk.Grp.inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:11:15.05284+00:00
-- url     : https://prove2.me/submissions/16a648a1-3ecf-46d1-8543-bc27f31a002a

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_16.hex_0d.Thm_WlocSk_Grp_inv_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped ENNReal
open WlocSk
open WlocSk.Grp
variable {k r : ℕ}
namespace WlocSk.Grp
theorem _root_.solution {g : Mat k r} (hg : g ∈ Gr k r) : g⁻¹ = Formalism.QuantumDeterminants.Hpk k r * gᴴ * Formalism.QuantumDeterminants.Hpk k r :=
  Matrix.inv_eq_left_inv (inv_left hg)
end WlocSk.Grp
