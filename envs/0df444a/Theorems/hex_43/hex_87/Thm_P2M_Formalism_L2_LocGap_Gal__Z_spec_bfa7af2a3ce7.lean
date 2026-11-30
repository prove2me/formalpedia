-- Prove2me | Theorems.hex_43.hex_87.Thm_P2M_Formalism_L2_LocGap_Gal__Z_spec_bfa7af2a3ce7
-- name    : P2M_Formalism_L2_LocGap_Gal__Z_spec_bfa7af2a3ce7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:55:55.390942+00:00
-- url     : https://prove2.me/theorems/43876756-21cc-4771-9bd3-458290b3bbe2
-- title:
--   P2 M Formalism L2 Loc Gap Gal  Z spec bfa7af2a3ce7: P2 M Formalism L2 Loc Gap Gal  Z spec bfa7af2a3ce7
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal  Z spec bfa7af2a3ce7 construction uses the P2 M Formalism L2 Loc Gap Gal  Z spec bfa7af2a3ce7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormSubToZModPowVal.lean#L30-L32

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

theorem P2M_Formalism_L2_LocGap_Gal__Z_spec_bfa7af2a3ce7 (g : GQ l) (m : ℕ) (ζ : Om l) (h : ζ ^ (l ^ m) = 1) :
    g ζ = ζ ^ (((χZ l g : ℤ_[l]ˣ) : ℤ_[l]).toZModPow m).val := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«χZ_spec» := P2M_Formalism_L2_LocGap_Gal__Z_spec_bfa7af2a3ce7
