-- Prove2me | solution 1 for WlocSk.HM.emb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:41:31.933385+00:00
-- url     : https://prove2.me/submissions/4c251176-b265-4012-9621-3ba513ef8349

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_d7.hex_9e.Thm_WlocSk_HM_emb_form
import Theorems.hex_12.hex_3e.Thm_WlocSk_HM_Hpk_eq
import Theorems.hex_3d.hex_4d.Thm_WlocSk_HM_sand_inj
import Theorems.hex_6c.hex_ba.Thm_Formalism_FourierDecayAlt_P_B2x3_Hpk_eq
import Theorems.hex_ad.hex_d8.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_form
import Theorems.hex_2d.hex_21.Thm_Formalism_FourierDecayAlt_P_B2x3_sand_inj
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8e.hex_2e.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_eq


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
    embWb k r a ∈ UH (Hpk k r) ↔ aᴴ * Hb k * a = Hb k := by
  show (embWb k r a)ᴴ * Hpk k r * embWb k r a = Hpk k r ↔ _
  rw [emb_form]
  constructor
  · intro h
    exact sand_inj (add_right_cancel (h.trans (Hpk_eq (k := k) (r := r))))
  · intro h
    rw [h]
    exact Hpk_eq.symm
end WlocSk.HM
