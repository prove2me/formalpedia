-- Prove2me | Theorems.hex_0c.hex_1d.Thm_KStar_TotallyRealRoots_nu_le_of_princ_le
-- name    : KStar.TotallyRealRoots.nu_le_of_princ_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:42.92665+00:00
-- url     : https://prove2.me/theorems/0c1d70a3-da13-5c83-ad3a-4a1ecb8f308d
-- title:
--   Totally Real Roots: nu le of princ le
-- statement:
--   The Totally Real Roots construction uses the nu le of princ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/NuFinite.lean#L41-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/NuFinite.lean#L41-L58

import Definitions.hex_45.hex_1b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFormula
import Definitions.hex_51.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_PrincTop
import Definitions.hex_ed.hex_52.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFinite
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

theorem KStar.TotallyRealRoots.nu_le_of_princ_le {U : Subgroup ℤ_[l]ˣ} {s tr : ℕ} (h : princ l s ≤ U) (htr : Odd tr) :
    nu l U tr ≤ ((max 1 s + padicValNat l tr : ℕ) : ℕ∞) := by sorry
