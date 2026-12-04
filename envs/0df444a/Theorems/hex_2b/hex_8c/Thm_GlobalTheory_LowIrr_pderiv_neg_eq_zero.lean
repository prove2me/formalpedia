-- Prove2me | Theorems.hex_2b.hex_8c.Thm_GlobalTheory_LowIrr_pderiv_neg_eq_zero
-- name    : GlobalTheory.LowIrr.pderiv_neg_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:48:01.259943+00:00
-- url     : https://prove2.me/theorems/2b8c241c-bb72-5609-ab17-8d2da0ecb153
-- title:
--   Low Irr: pderiv neg eq zero
-- statement:
--   The Low Irr construction uses the pderiv neg eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionRowCapelliFormula.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionRowCapelliFormula.lean#L8-L11

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_15.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionRowCapelliFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.pderiv_neg_eq_zero {P Q R S : ℕ} (f : Pol P Q R S)
    (hf : ∀ l ∈ f.vars, linePos l = true) (l : Ln P Q R S) (hl : linePos l = false) :
    pderiv l f = 0 := by sorry
