-- Prove2me | Theorems.hex_1a.hex_c4.Thm_GlobalTheory_FinGL_Mir_exists_transv
-- name    : GlobalTheory.FinGL.Mir.exists_transv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:36:01.975169+00:00
-- url     : https://prove2.me/theorems/1ac4f6d7-ff61-5518-bd93-97352b494b84
-- title:
--   Mir: exists transv
-- statement:
--   The Mir construction uses the exists transv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L314-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L314-L332

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ}

theorem GlobalTheory.FinGL.Mir.exists_transv {a e e' m : ℕ} {s t : Fin n} (hst : s < t)
    (hz : ¬ ((s.val = a ∧ t.val < e) ∨ (e' ≤ s.val ∧ t.val = m))) (c : F) :
    ∃ u ∈ pat F n a e e' m, (u : Matrix (Fin n) (Fin n) F) s t = c := by sorry
