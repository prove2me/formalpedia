-- Prove2me | Theorems.hex_12.hex_99.Thm_Formalism_L2_G_settingOL
-- name    : Formalism.L2.G.settingOL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:18:54.821377+00:00
-- url     : https://prove2.me/theorems/12990e36-b695-5c64-9b32-58141d2b41dd
-- title:
--   G: setting OL
-- statement:
--   The G construction uses the setting OL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/CharZeroWittQuadratic.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/CharZeroWittQuadratic.lean#L52-L55

import Definitions.hex_55.hex_25.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_GoodRingWittExtension
import Definitions.hex_4a.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IsLocalRingOfComplete
import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSubPlacesConst
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G Formalism.BasicNotions.Examples₂ IsLocalRing IntermediateField
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
variable (L : Type) [Field L] [Algebra (KO p n) L] [FiniteDimensional (KO p n) L] [Algebra (OO p n) L]
  [IsScalarTower (OO p n) (KO p n) L]

theorem Formalism.L2.G.settingOL (h5 : 5 ≤ p) (h2 : 2 ≤ n) (he : Even n) :
    HidaSetting p n (WQ p n) (QQ p n) (OL p n L) L ((extOf p n L).φK.comp (iota p n)) (sig p n)
      ((extOf p n L).φ.comp (jO p n)) ((extOf p n L).φ (wU p n)) := by sorry
