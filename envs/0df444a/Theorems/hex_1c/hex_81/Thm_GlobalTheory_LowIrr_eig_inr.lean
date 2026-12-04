-- Prove2me | Theorems.hex_1c.hex_81.Thm_GlobalTheory_LowIrr_eig_inr
-- name    : GlobalTheory.LowIrr.eig_inr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:47:27.435718+00:00
-- url     : https://prove2.me/theorems/1c811e35-c07a-5a6e-8663-03339c666d86
-- title:
--   Low Irr: eig inr
-- statement:
--   The Low Irr construction uses the eig inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L32-L39

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.eig_inr {P Q R S : ℕ} (j : Fin Q) (α : Ln P Q R S →₀ ℕ) :
    (∑ c, lineSign (Sum.inr j : Ix P Q) c * (((α (Sum.inr j, c) : ℕ) : ℂ) + 1 / 2)) =
      ((∑ d : Fin S, α (Sum.inr j, Sum.inr d) : ℕ) : ℂ) - ((∑ c : Fin R, α (Sum.inr j, Sum.inl c) : ℕ) : ℂ)
        - ((R : ℂ) - S) / 2 := by sorry
