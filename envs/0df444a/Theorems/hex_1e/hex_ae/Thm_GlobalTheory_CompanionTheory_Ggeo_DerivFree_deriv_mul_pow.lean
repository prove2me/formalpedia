-- Prove2me | Theorems.hex_1e.hex_ae.Thm_GlobalTheory_CompanionTheory_Ggeo_DerivFree_deriv_mul_pow
-- name    : GlobalTheory.CompanionTheory.Ggeo.DerivFree.deriv_mul_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:19:14.553445+00:00
-- url     : https://prove2.me/theorems/1eae1852-29b4-483a-ac5a-957d40f8e3e5
-- title:
--   Deriv Free: deriv mul pow
-- statement:
--   The Deriv Free construction uses the deriv mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NilpotentDerivationRank.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NilpotentDerivationRank.lean#L8-L12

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

theorem GlobalTheory.CompanionTheory.Ggeo.DerivFree.deriv_mul_pow (D : Derivation k R R) {z : R} (hz : D z = 1) {c : R} (hc : D c = 0) (m : ℕ) :
    D (c * z ^ m) = (m : R) * c * z ^ (m - 1) := by sorry
