-- Prove2me | Theorems.hex_34.hex_04.Thm_P2M_UpperTheory_Comparison__level_gm_le_on_family_scales_fe251d958d16
-- name    : P2M_UpperTheory_Comparison__level_gm_le_on_family_scales_fe251d958d16
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:41:04.252201+00:00
-- url     : https://prove2.me/theorems/3404c03b-af99-50b1-ac39-711f4d44ebfa
-- title:
--   P2 M Upper Theory Comparison  level gm le on family scales fe251d958d16: P2 M Upper Theory Comparison  level gm le on family scales fe251d958d16
-- statement:
--   The P2 M Upper Theory Comparison  level gm le on family scales fe251d958d16 construction uses the P2 M Upper Theory Comparison  level gm le on family scales fe251d958d16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/LevelGmLeOnFamilyScales.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/LevelGmLeOnFamilyScales.lean#L28-L30

import Definitions.hex_fc.hex_6d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
import Definitions.hex_f2.hex_51.Def_Formalism_SharpRestriction_GlobalSchurBounds_TieGlobal
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c4.hex_fc.Def_Development_AutomorphicArithmetic_PrimitiveCosets_LevelGmLeOnFamilyScales
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Comparison₂
open Formalism.HC Formalism.MainNotions Formalism.BasicNotions

theorem P2M_UpperTheory_Comparison__level_gm_le_on_family_scales_fe251d958d16 (Λ : Level) :
    ChebyshevInequalityOnWindows (Fam := FamP) (fun Fm => Fm.toFamCore) (fun Fm => ChainTied Fm) Λ := by sorry

alias «UpperTheory».«Comparison₂».«level_gm_le_on_family_scales» := P2M_UpperTheory_Comparison__level_gm_le_on_family_scales_fe251d958d16
