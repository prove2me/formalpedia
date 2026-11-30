-- Prove2me | Theorems.hex_11.hex_94.Thm_UpperTheory_V_X_lx_partial
-- name    : UpperTheory.V.X.lx_partial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:40.924949+00:00
-- url     : https://prove2.me/theorems/1194c397-d71e-56e3-9e6d-3a7a82532433
-- title:
--   X: lx partial
-- statement:
--   The X construction uses the lx partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/LxPartial.lean#L15-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/LxPartial.lean#L15-L114

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_LxPartial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.X

theorem UpperTheory.V.X.lx_partial {K : Type} [Field K] [CharZero K] (f N : ℕ) [NeZero N] (hf : 0 < f) (hc : Nat.Coprime f N) (φ : ℕ → K)
    (hper : ∀ a, φ (a + f) = φ a) (B : Subring K) (hφ : ∀ a, φ a ∈ B) (hN : (N : K)⁻¹ ∈ B) :
    ∃ (g : ZMod N → K) (c : K), (∀ u, g u ∈ B) ∧ c ∈ B ∧
      (∀ t : ℕ, f * t ≤ N → ∀ u, g u - g (u - (f * t : ℕ)) = t * c - if u.val < f * t then φ u.val else 0) ∧
      ∀ ξ : ZMod N → K, ∑ u, ξ u = 0 → ∑ a ∈ range (f * N), φ a * ξ a * a = (f * N : ℕ) * ∑ u, ξ u * g u := by sorry
