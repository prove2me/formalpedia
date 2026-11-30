-- Prove2me | Theorems.hex_0e.hex_a5.Thm_GlobalTheory_CompanionTheory_Ggeo_DerivFree_iter_smul
-- name    : GlobalTheory.CompanionTheory.Ggeo.DerivFree.iter_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:00.350162+00:00
-- url     : https://prove2.me/theorems/0ea5ec23-e0e5-445f-9e28-1a4b53b554da
-- title:
--   Deriv Free: iter smul
-- statement:
--   The Deriv Free construction uses the iter smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NilpotentDerivationRank.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NilpotentDerivationRank.lean#L44-L50

import Mathlib
import Definitions.hex_d3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.DerivFree
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]

theorem GlobalTheory.CompanionTheory.Ggeo.DerivFree.iter_smul (D : Derivation k R R) (n : ℕ) (r : k) (a : R) :
    (⇑D)^[n] (r • a) = r • (⇑D)^[n] a := by sorry
