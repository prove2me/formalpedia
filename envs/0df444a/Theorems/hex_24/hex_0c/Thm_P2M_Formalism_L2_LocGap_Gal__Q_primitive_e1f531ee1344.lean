-- Prove2me | Theorems.hex_24.hex_0c.Thm_P2M_Formalism_L2_LocGap_Gal__Q_primitive_e1f531ee1344
-- name    : P2M_Formalism_L2_LocGap_Gal__Q_primitive_e1f531ee1344
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:56:33.0398+00:00
-- url     : https://prove2.me/theorems/240c14c2-e9a3-5c33-bb51-d6fba7eaf4e4
-- title:
--   P2 M Formalism L2 Loc Gap Gal  Q primitive e1f531ee1344: P2 M Formalism L2 Loc Gap Gal  Q primitive e1f531ee1344
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal  Q primitive e1f531ee1344 construction uses the P2 M Formalism L2 Loc Gap Gal  Q primitive e1f531ee1344 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L84-L95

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

theorem P2M_Formalism_L2_LocGap_Gal__Q_primitive_e1f531ee1344 (m : ℕ) : IsPrimitiveRoot (ζQ l m) (l ^ m) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«ζQ_primitive» := P2M_Formalism_L2_LocGap_Gal__Q_primitive_e1f531ee1344
