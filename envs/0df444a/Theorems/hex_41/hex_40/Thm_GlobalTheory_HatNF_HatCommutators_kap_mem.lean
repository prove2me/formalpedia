-- Prove2me | Theorems.hex_41.hex_40.Thm_GlobalTheory_HatNF_HatCommutators_kap_mem
-- name    : GlobalTheory.HatNF.HatCommutators.kap_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:57:55.717248+00:00
-- url     : https://prove2.me/theorems/41401049-1e5a-5a0f-8e7f-752a20e67e76
-- title:
--   Hat Commutators: kap mem
-- statement:
--   The Hat Commutators construction uses the kap mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/R0MemNfSpanOfHatHyp.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/R0MemNfSpanOfHatHyp.lean#L71-L72

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_b6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_R0MemNfSpanOfHatHyp
import Theorems.hex_c0.hex_4f.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_mem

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
variable [StarRing A] {P : M.Par} (d : Q.NFData P A)

theorem GlobalTheory.HatNF.HatCommutators.kap_mem (f : M.Ty P → ℂ) : d.κ f ∈ bmon d := by sorry
