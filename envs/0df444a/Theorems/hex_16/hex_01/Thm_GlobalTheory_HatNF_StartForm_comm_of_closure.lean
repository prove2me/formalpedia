-- Prove2me | Theorems.hex_16.hex_01.Thm_GlobalTheory_HatNF_StartForm_comm_of_closure
-- name    : GlobalTheory.HatNF.StartForm.comm_of_closure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:57:57.680269+00:00
-- url     : https://prove2.me/theorems/16012535-fc36-5b2e-bf46-4f45c186194b
-- title:
--   Start Form: comm of closure
-- statement:
--   The Start Form construction uses the comm of closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameStartConstantsNormalFormEmptyWord.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameStartConstantsNormalFormEmptyWord.lean#L22-L31

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_ef.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameStartConstantsNormalFormEmptyWord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.StartForm
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}

theorem GlobalTheory.HatNF.StartForm.comm_of_closure (L : LevelData A r) {x y : A} (hx : x ∈ Submonoid.closure L.fns)
    (hy : y ∈ Submonoid.closure L.fns) : Commute x y := by sorry
