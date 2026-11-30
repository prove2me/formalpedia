-- Prove2me | Theorems.hex_21.hex_8b.Thm_GlobalTheory_ArtinSpan_mul_pow_mem
-- name    : GlobalTheory.ArtinSpan.mul_pow_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:30:55.036287+00:00
-- url     : https://prove2.me/theorems/218bf657-94ba-4004-9994-740acdf79ed8
-- title:
--   Artin Span: mul pow mem
-- statement:
--   The Artin Span construction uses the mul pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialReductionModElementary.lean#L58-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialReductionModElementary.lean#L58-L76

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArtinSpan
open Polynomial
variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] {N : ℕ}

theorem GlobalTheory.ArtinSpan.mul_pow_mem (x : Fin N → Q) (j : Fin N) (k : ℕ) (hk : k ≤ (j : ℕ)) {a : Q}
    (ha : a ∈ artinSpan R x ((j : ℕ) + 1)) : a * x j ^ k ∈ artinSpan R x j := by sorry
