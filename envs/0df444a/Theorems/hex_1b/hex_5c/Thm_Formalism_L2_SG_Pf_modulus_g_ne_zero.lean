-- Prove2me | Theorems.hex_1b.hex_5c.Thm_Formalism_L2_SG_Pf_modulus_g_ne_zero
-- name    : Formalism.L2.SG.Pf.modulus_g_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:23:30.105053+00:00
-- url     : https://prove2.me/theorems/1b5c9e98-c273-5a69-8f1f-e8338f823216
-- title:
--   Pf: modulus g ne zero
-- statement:
--   The Pf construction uses the modulus g ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L623-L625
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L623-L625

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.modulus_g_ne_zero : X.B.g ≠ 0 := by sorry
