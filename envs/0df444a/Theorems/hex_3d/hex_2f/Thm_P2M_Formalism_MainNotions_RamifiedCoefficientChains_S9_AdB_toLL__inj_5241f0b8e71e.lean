-- Prove2me | Theorems.hex_3d.hex_2f.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__inj_5241f0b8e71e
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__inj_5241f0b8e71e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:44:11.272161+00:00
-- url     : https://prove2.me/theorems/3d2ffab0-4348-5f5a-9abf-b911f0fc9570
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B to LL  inj 5241f0b8e71e: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B to LL  inj 5241f0b8e71e
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B to LL  inj 5241f0b8e71e construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B to LL  inj 5241f0b8e71e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingClausesAtUniformizer.lean#L159-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingClausesAtUniformizer.lean#L159-L160

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
variable {O LL : Type*} [CommRing O] [IsDomain O] [Field LL] [Algebra O LL] [IsFractionRing O LL]
variable {ι : Type*} [Fintype ι]

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__inj_5241f0b8e71e : Function.Injective (toLLι (O := O) (LL := LL) (ι := ι)) := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«AdB».«toLLι_inj» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__inj_5241f0b8e71e
