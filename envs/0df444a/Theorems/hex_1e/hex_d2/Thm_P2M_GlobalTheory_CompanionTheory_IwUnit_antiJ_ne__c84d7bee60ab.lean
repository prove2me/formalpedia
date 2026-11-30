-- Prove2me | Theorems.hex_1e.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_IwUnit_antiJ_ne__c84d7bee60ab
-- name    : P2M_GlobalTheory_CompanionTheory_IwUnit_antiJ_ne__c84d7bee60ab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:39.755723+00:00
-- url     : https://prove2.me/theorems/1ed210d1-b122-5624-a67b-1aada01b19a4
-- title:
--   P2 M Global Theory Companion Theory Iw Unit anti J ne  c84d7bee60ab: P2 M Global Theory Companion Theory Iw Unit anti J ne  c84d7bee60ab
-- statement:
--   The P2 M Global Theory Companion Theory Iw Unit anti J ne  c84d7bee60ab construction uses the P2 M Global Theory Companion Theory Iw Unit anti J ne  c84d7bee60ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L66-L67

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_IwUnit_antiJ_ne__c84d7bee60ab {j k : Fin n} (h : k ≠ Fin.rev j) : antiJ L n k j = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«IwUnit».«antiJ_ne'» := P2M_GlobalTheory_CompanionTheory_IwUnit_antiJ_ne__c84d7bee60ab
