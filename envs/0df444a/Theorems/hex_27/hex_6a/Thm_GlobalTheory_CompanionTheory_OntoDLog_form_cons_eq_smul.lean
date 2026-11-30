-- Prove2me | Theorems.hex_27.hex_6a.Thm_GlobalTheory_CompanionTheory_OntoDLog_form_cons_eq_smul
-- name    : GlobalTheory.CompanionTheory.OntoDLog.form_cons_eq_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:44:52.390596+00:00
-- url     : https://prove2.me/theorems/276a062c-7b43-4170-bf15-c24ec0a0f999
-- title:
--   Onto DLog: form cons eq smul
-- statement:
--   The Onto DLog construction uses the form cons eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsEqSmul.lean#L20-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsEqSmul.lean#L20-L48

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_a5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoDLog
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.OntoDLog.form_cons_eq_smul {a : ℕ} (f h g₀ : A) (g : Fin a → A) (k : Fin a)
    (hk : g k = f * h) :
    form K g₀ (Fin.cons f g : Fin (a + 1) → A) =
      f • form K g₀ (Fin.cons f (Function.update g k h) : Fin (a + 1) → A) := by sorry
