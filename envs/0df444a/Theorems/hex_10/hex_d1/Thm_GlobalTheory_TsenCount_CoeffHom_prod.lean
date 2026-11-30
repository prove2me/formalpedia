-- Prove2me | Theorems.hex_10.hex_d1.Thm_GlobalTheory_TsenCount_CoeffHom_prod
-- name    : GlobalTheory.TsenCount.CoeffHom.prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:41:34.465943+00:00
-- url     : https://prove2.me/theorems/10d10bf3-b0bd-441b-8e86-dfb032c770a4
-- title:
--   Coeff Hom: prod
-- statement:
--   The Coeff Hom construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L34-L39

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.TsenCount
open Polynomial
variable {σ k : Type} [CommRing k]

theorem GlobalTheory.TsenCount.CoeffHom.prod {ι : Type} (s : Finset ι) (e : ι → ℕ) (p : ι → (MvPolynomial σ k)[X])
    (h : ∀ i, CoeffHom (e i) (p i)) : CoeffHom (∑ i ∈ s, e i) (∏ i ∈ s, p i) := by sorry
