-- Prove2me | Theorems.hex_3a.hex_64.Thm_GlobalTheory_GenCoef_LduLead_lead_ne_zero
-- name    : GlobalTheory.GenCoef.LduLead.lead_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T12:55:44.306335+00:00
-- url     : https://prove2.me/theorems/3a643ff9-713d-55d0-9593-5c16a33aa63e
-- title:
--   Ldu Lead: lead ne zero
-- statement:
--   The Ldu Lead construction uses the lead ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericGaussFactorisationCoeffSmulInjective.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericGaussFactorisationCoeffSmulInjective.lean#L60-L63

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_f2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGaussFactorisationCoeffSmulInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
open GlobalTheory GlobalTheory.GenCoef GlobalTheory.GenCoef.LduLead

theorem GlobalTheory.GenCoef.LduLead.lead_ne_zero (N : ℕ) (v : Fin N × Fin N) : lead N v ≠ 0 := by sorry
