-- Prove2me | solution 1 for GlobalTheory.HatNF.HatCommutators.Dri_Dr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:41:46.727019+00:00
-- url     : https://prove2.me/submissions/daaf0b78-c271-4e34-a9af-30b1921bd262

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_b6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_R0MemNfSpanOfHatHyp
import Theorems.hex_65.hex_92.Thm_GlobalTheory_HatNF_HatCommutators_ofFn_mul_inv
import Theorems.hex_ff.hex_53.Thm_GlobalTheory_HatNF_HatCommutators_c_mem
import Theorems.hex_de.hex_ea.Thm_GlobalTheory_HatNF_HatCommutators_ci_mem
import Theorems.hex_ef.hex_95.Thm_GlobalTheory_HatNF_HatCommutators_fcomm
import Theorems.hex_f6.hex_6e.Thm_Formalism_FourierDecayAlt_P_Fr8_fcomm
import Theorems.hex_64.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx6_fcomm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.HatCommutators
variable {A : Type} [Ring A] [Algebra ℂ A]
variable {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.HatCommutators
theorem _root_.solution : L.Dri * L.Dr = 1 :=
  ofFn_mul_inv _ _ L.ci_c fun l m => fcomm L (c_mem L l) (ci_mem L m)
end GlobalTheory.HatNF.HatCommutators
