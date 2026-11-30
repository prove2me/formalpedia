-- Prove2me | Theorems.hex_36.hex_70.Thm_KStar_TotallyRealRoots_exists_lift_level
-- name    : KStar.TotallyRealRoots.exists_lift_level
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:10:59.146789+00:00
-- url     : https://prove2.me/theorems/36700670-261a-5f2c-91ec-e31ca1d314fe
-- title:
--   Totally Real Roots: exists lift level
-- statement:
--   The Totally Real Roots construction uses the exists lift level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/LevelLift.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/LevelLift.lean#L63-L69

import Definitions.hex_2d.hex_1a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LevelGroupSupLevelInertia
import Definitions.hex_41.hex_d8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LevelLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]

theorem KStar.TotallyRealRoots.exists_lift_level {N : ℕ} [NeZero N] (h : (ZMod N)ˣ) (u : ℤ_[l]ˣ)
    (hu : ZMod.unitsMap (Nat.ordProj_dvd N l) h = redPow l (N.factorization l) u) (b : ℕ) :
    ∃ a : (ZMod (N * l ^ b))ˣ, ZMod.unitsMap (Nat.dvd_mul_right N (l ^ b)) a = h ∧
      ZMod.unitsMap (Nat.dvd_mul_left (l ^ b) N) a = redPow l b u := by sorry
