-- Prove2me | Theorems.hex_32.hex_3c.Thm_GlobalTheory_FockCasimir_casimir_fockAct1_sub_casimir_fockAct2
-- name    : GlobalTheory.FockCasimir.casimir_fockAct1_sub_casimir_fockAct2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:30:24.090733+00:00
-- url     : https://prove2.me/theorems/323cc416-948e-4e06-b378-26640e0e9002
-- title:
--   Fock Casimir: casimir fock Act1 sub casimir fock Act2
-- statement:
--   The Fock Casimir construction uses the casimir fock Act1 sub casimir fock Act2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirFockAct1SubCasimirFockAct2.lean#L79-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirFockAct1SubCasimirFockAct2.lean#L79-L103

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockCasimir
variable {p q r s : ℕ}

theorem GlobalTheory.FockCasimir.casimir_fockAct1_sub_casimir_fockAct2 : ∀ (p q r s : ℕ),
    casimir (fockAct1 p q r s) - casimir (fockAct2 p q r s) =
      ((((p + q : ℕ) : ℂ) * ((r + s : ℕ) : ℂ) * (((r + s : ℕ) : ℂ) - ((p + q : ℕ) : ℂ))) / 4) •
        (1 : Module.End ℂ (Pol p q r s)) := by sorry
