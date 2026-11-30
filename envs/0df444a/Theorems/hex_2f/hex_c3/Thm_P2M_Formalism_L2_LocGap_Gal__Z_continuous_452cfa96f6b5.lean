-- Prove2me | Theorems.hex_2f.hex_c3.Thm_P2M_Formalism_L2_LocGap_Gal__Z_continuous_452cfa96f6b5
-- name    : P2M_Formalism_L2_LocGap_Gal__Z_continuous_452cfa96f6b5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:53.789944+00:00
-- url     : https://prove2.me/theorems/2fc35b50-f3bf-57d2-8f90-8768eba5c3db
-- title:
--   P2 M Formalism L2 Loc Gap Gal  Z continuous 452cfa96f6b5: P2 M Formalism L2 Loc Gap Gal  Z continuous 452cfa96f6b5
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal  Z continuous 452cfa96f6b5 construction uses the P2 M Formalism L2 Loc Gap Gal  Z continuous 452cfa96f6b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L25-L28

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
variable {l}

theorem P2M_Formalism_L2_LocGap_Gal__Z_continuous_452cfa96f6b5 : Continuous (χZ l) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«χZ_continuous» := P2M_Formalism_L2_LocGap_Gal__Z_continuous_452cfa96f6b5
