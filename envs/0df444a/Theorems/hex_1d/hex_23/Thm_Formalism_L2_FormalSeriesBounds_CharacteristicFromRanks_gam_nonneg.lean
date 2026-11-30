-- Prove2me | Theorems.hex_1d.hex_23.Thm_Formalism_L2_FormalSeriesBounds_CharacteristicFromRanks_gam_nonneg
-- name    : Formalism.L2.FormalSeriesBounds.CharacteristicFromRanks.gam_nonneg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:55:42.539682+00:00
-- url     : https://prove2.me/theorems/1d23fda8-f9e4-46f4-970e-693ce711b311
-- title:
--   Characteristic From Ranks: gam nonneg
-- statement:
--   The Characteristic From Ranks construction uses the gam nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CharacteristicFromRanks.lean#L309-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CharacteristicFromRanks.lean#L309-L312

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_CharacterGerms_Interface
import Definitions.hex_96.hex_2d.Def_Formalism_LocalToGlobal_CharacterGerms_ExistsStrictMonoMinor
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_CharacteristicFromRanks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.CharacteristicFromRanks
variable {C : Type} [Field C]

theorem Formalism.L2.FormalSeriesBounds.CharacteristicFromRanks.gam_nonneg {l : ℕ} (hl : 1 < l) : 0 ≤ gam l := by sorry
