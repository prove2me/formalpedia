-- Prove2me | Theorems.hex_36.hex_f0.Thm_P2M_GlobalTheory_CMVal_IdealIdele_one_apply__285dd59d5e0b
-- name    : P2M_GlobalTheory_CMVal_IdealIdele_one_apply__285dd59d5e0b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:36:38.71825+00:00
-- url     : https://prove2.me/theorems/36f0424b-1f38-57ce-a4ec-45806d689faf
-- title:
--   P2 M Global Theory CMVal Ideal Idele one apply  285dd59d5e0b: P2 M Global Theory CMVal Ideal Idele one apply  285dd59d5e0b
-- statement:
--   The P2 M Global Theory CMVal Ideal Idele one apply  285dd59d5e0b construction uses the P2 M Global Theory CMVal Ideal Idele one apply  285dd59d5e0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformiserIdeleMultiplicativeOnIdeals.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformiserIdeleMultiplicativeOnIdeals.lean#L44-L44

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdeals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.IdealIdele
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_CMVal_IdealIdele_one_apply__285dd59d5e0b (w : HeightOneSpectrum (𝓞 E)) : ((1 : (Af E)ˣ) : Af E) w = 1 := by sorry

alias «GlobalTheory».«CMVal».«IdealIdele».«one_apply'» := P2M_GlobalTheory_CMVal_IdealIdele_one_apply__285dd59d5e0b
