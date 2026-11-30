-- Prove2me | solution 1 for WlocSk.HM.emb_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:10:53.403259+00:00
-- url     : https://prove2.me/submissions/15d17188-171f-4909-8f91-219b3efdc6bd

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_fc.hex_98.Thm_WlocSk_HM_Hpk_Em
import Theorems.hex_7e.hex_76.Thm_WlocSk_HM_sandwich
import Theorems.hex_ed.hex_a5.Thm_WlocSk_HM_emb_conjT
import Theorems.hex_70.hex_08.Thm_WlocSk_HM_EmT_Hpk
import Theorems.hex_25.hex_8e.Thm_Formalism_FourierDecayAlt_P_B2x3_EmT_Hpk
import Theorems.hex_9f.hex_60.Thm_Formalism_FourierDecayAlt_P_B2x3_Hpk_Em
import Theorems.hex_47.hex_06.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_conjT
import Theorems.hex_44.hex_f2.Thm_Formalism_FourierDecayAlt_P_B2x3_sandwich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (a : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    (embWb k r a)ᴴ * Hpk k r * embWb k r a =
      Em k r * (aᴴ * Hb k * a) * (Em k r)ᵀ + (1 - Em k r * (Em k r)ᵀ) * Hpk k r * (1 - Em k r * (Em k r)ᵀ) := by
  rw [emb_conjT]
  exact sandwich _ _ _ _ Hpk_Em EmT_Hpk
end WlocSk.HM
