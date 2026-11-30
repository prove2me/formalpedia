-- Prove2me | Theorems.hex_41.hex_10.Thm_Formalism_ELL_RootExponentBounds_tb
-- name    : Formalism.ELL.RootExponentBounds.tb
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:59:44.311813+00:00
-- url     : https://prove2.me/theorems/41103f54-5787-46f4-9203-51f1e6770564
-- title:
--   Root Exponent Bounds: tb
-- statement:
--   The Root Exponent Bounds construction uses the tb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/Change.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/Change.lean#L16-L21

import Mathlib
import Definitions.hex_ba.hex_53.Def_Formalism_EllipticTorsion_ChangeIntegral
import Definitions.hex_52.hex_3d.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Change
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ELL Formalism.G
open Formalism Formalism.ELL Formalism.ELL.RootExponentBounds
universe u
variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem Formalism.ELL.RootExponentBounds.tb {a r : K} (k n : ℕ) (ha : ‖a‖ ≤ 1) (hr : 1 ≤ ‖r‖) (hk : k ≤ n) :
    ‖a * r ^ k‖ ≤ ‖r‖ ^ n := by sorry
