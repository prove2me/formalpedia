-- Prove2me | Theorems.hex_42.hex_01.Thm_GroundTheory_PAdicHodge_WAFrac_exists_pair_phi
-- name    : GroundTheory.PAdicHodge.WAFrac.exists_pair_phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:34:42.678898+00:00
-- url     : https://prove2.me/theorems/4201a02b-2fda-5dcf-bf15-fdf0f452afde
-- title:
--   WAFrac: exists pair phi
-- statement:
--   The WAFrac construction uses the exists pair phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean#L45-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean#L45-L114

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open ACris
open GroundTheory.PAdicHodge.WAFrac
variable {p : ℕ} [hp : Fact p.Prime]
variable {G R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ_[p] R]

theorem GroundTheory.PAdicHodge.WAFrac.exists_pair_phi (φ : R →+* R) (hφ : Function.Injective φ)
    (hφq : ∀ q : ℚ_[p], φ (algebraMap ℚ_[p] R q) = algebraMap ℚ_[p] R q)
    (g : G → R →+* R) (hg : ∀ σ, Function.Injective (g σ))
    (hgq : ∀ σ (q : ℚ_[p]), g σ (algebraMap ℚ_[p] R q) = algebraMap ℚ_[p] R q)
    (hgφ : ∀ σ x, g σ (φ x) = φ (g σ x)) {t : R} (ht : φ t = (p : R) * t)
    (hper : ∀ x : R, (∀ σ, g σ x = x) → ∃ n d, 0 < d ∧ φ^[n + d] x = φ^[n] x)
    (hfix : ∀ x y : R, y ≠ 0 → (∀ σ, g σ x * y = x * g σ y) → ∃ z : R, (∀ σ, g σ z = z) ∧ x = z * y)
    (c : G → ℚ_[p]) {a b : R} (hb : b ≠ 0)
    (hrel : ∀ σ, g σ a * b - a * g σ b = algebraMap ℚ_[p] R (c σ) * t * g σ b * b) :
    ∃ a' b' : R, b' ≠ 0 ∧ φ a' * b' = (p : R) * a' * φ b' ∧
      ∀ σ, g σ a' * b' - a' * g σ b' = algebraMap ℚ_[p] R (c σ) * t * g σ b' * b' := by sorry
