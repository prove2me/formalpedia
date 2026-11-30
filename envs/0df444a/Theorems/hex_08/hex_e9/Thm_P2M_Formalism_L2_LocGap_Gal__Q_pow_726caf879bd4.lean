-- Prove2me | Theorems.hex_08.hex_e9.Thm_P2M_Formalism_L2_LocGap_Gal__Q_pow_726caf879bd4
-- name    : P2M_Formalism_L2_LocGap_Gal__Q_pow_726caf879bd4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:16:50.050869+00:00
-- url     : https://prove2.me/theorems/08e925c5-2b5f-40cf-8a9f-09fb1d1380eb
-- title:
--   P2 M Formalism L2 Loc Gap Gal  Q pow 726caf879bd4: P2 M Formalism L2 Loc Gap Gal  Q pow 726caf879bd4
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal  Q pow 726caf879bd4 construction uses the P2 M Formalism L2 Loc Gap Gal  Q pow 726caf879bd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L73-L77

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
variable (l)

theorem P2M_Formalism_L2_LocGap_Gal__Q_pow_726caf879bd4 (m k : ℕ) : ζQ l (m + k) ^ (l ^ k) = ζQ l m := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«ζQ_pow» := P2M_Formalism_L2_LocGap_Gal__Q_pow_726caf879bd4
