-- Prove2me | Theorems.hex_3a.hex_53.Thm_KStar_TotallyRealRoots_princ_one_eq_ker
-- name    : KStar.TotallyRealRoots.princ_one_eq_ker
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:57:16.522726+00:00
-- url     : https://prove2.me/theorems/3a53c7af-bac4-4e87-b044-d6884ac7cf7f
-- title:
--   Totally Real Roots: princ one eq ker
-- statement:
--   The Totally Real Roots construction uses the princ one eq ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/UnitsMapSurjOfZmod.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/UnitsMapSurjOfZmod.lean#L23-L30

import Definitions.hex_56.hex_65.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LeNuIffPowMemPrinc
import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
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

theorem KStar.TotallyRealRoots.princ_one_eq_ker : princ l 1 = (red l).ker := by sorry
