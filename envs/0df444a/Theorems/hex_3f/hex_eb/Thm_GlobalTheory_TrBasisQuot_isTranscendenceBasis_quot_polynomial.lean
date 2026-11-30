-- Prove2me | Theorems.hex_3f.hex_eb.Thm_GlobalTheory_TrBasisQuot_isTranscendenceBasis_quot_polynomial
-- name    : GlobalTheory.TrBasisQuot.isTranscendenceBasis_quot_polynomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:52:00.723062+00:00
-- url     : https://prove2.me/theorems/3febf297-33f8-5961-86ef-84446ba6c18c
-- title:
--   Tr Basis Quot: is Transcendence Basis quot polynomial
-- statement:
--   The Tr Basis Quot construction uses the is Transcendence Basis quot polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormGramSize.lean#L11-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormGramSize.lean#L11-L66

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_49.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGramSize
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
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.TrBasisQuot

theorem GlobalTheory.TrBasisQuot.isTranscendenceBasis_quot_polynomial {k : Type} [Field k] {m : ℕ}
    (p : Polynomial (MvPolynomial (Fin m) k)) (hp : Prime p) (hdeg : 0 < p.natDegree) :
    IsTranscendenceBasis k (fun j : Fin m =>
      Ideal.Quotient.mk (Ideal.span {p}) (Polynomial.C (MvPolynomial.X j))) := by sorry
