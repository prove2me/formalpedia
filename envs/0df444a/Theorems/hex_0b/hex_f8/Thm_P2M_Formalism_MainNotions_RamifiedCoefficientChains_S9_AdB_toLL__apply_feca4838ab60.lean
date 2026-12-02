-- Prove2me | Theorems.hex_0b.hex_f8.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__apply_feca4838ab60
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__apply_feca4838ab60
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:44:01.717124+00:00
-- url     : https://prove2.me/theorems/0bf81a83-dbdb-5745-95e3-d7e11094b1f8
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B to LL  apply feca4838ab60: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B to LL  apply feca4838ab60
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B to LL  apply feca4838ab60 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B to LL  apply feca4838ab60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingClausesAtUniformizer.lean#L157-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingClausesAtUniformizer.lean#L157-L157

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__apply_feca4838ab60 (z : ι → O) (k : ι) : toLLι (LL := LL) z k = algebraMap O LL (z k) := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«AdB».«toLLι_apply» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__apply_feca4838ab60
