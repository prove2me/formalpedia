-- Prove2me | Theorems.hex_0a.hex_67.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionTailTerminalRegularBridgeV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionTailTerminalRegularBridgeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T23:54:28.103706+00:00
-- url     : https://prove2.me/theorems/0a6786c4-8cbc-5dfd-bc18-7f9d9a7ab061
-- title:
--   Regular tail terminal mark equals shifted terminal excursion
-- statement:
--   At an attained maximum-contact level with bounded path images and survival, the canonical terminal excursion equals the terminal excursion of the restarted pair. Direct wrapper around proved translation cfe77a3a isolating the terminal part of strict-tail regeneration for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Isolates the already-verified terminal bridge (v50 hPhiTermReg) via proved cfe77a3a; life/config/prior/final assembly remain in parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cf.hex_e7.Thm_Kyprianou_Ch06_Bridges_terminalExcursionTranslationAtSurvivingContactV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.canonicalExcursionTailTerminalRegularBridgeV2
    {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (w : Omega) (T0 s : NNReal)
    (hm : Monotone (fun t : NNReal => L t w))
    (hT : L T0 w = s)
    (hB : ∀ t : NNReal, BddAbove ((fun r : NNReal => X r w) '' Set.Icc 0 t))
    (hXc : X T0 w = runningMaximum X T0 w)
    (hsurv : (s : WithTop NNReal) < totalLocalTimeV2 L w) :
    terminalExcursionV2 X L w =
      terminalExcursionV2 (fun r z => X (T0 + r) z - X T0 z)
        (fun r z => L (T0 + r) z - L T0 z) w := by sorry
