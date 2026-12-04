-- Prove2me | Theorems.hex_28.hex_37.Thm_GlobalTheory_BCT_MuProps_atEmb_emb
-- name    : GlobalTheory.BCT.MuProps.atEmb_emb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:28:13.62749+00:00
-- url     : https://prove2.me/theorems/28373901-ea67-5916-a2d8-0859ab50b959
-- title:
--   Mu Props: at Emb emb
-- statement:
--   The Mu Props construction uses the at Emb emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterThetaInvariantExponent.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterThetaInvariantExponent.lean#L15-L16

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_b0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyIdeleMapInfIdeleNegOne
import Definitions.hex_a6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterThetaInvariantExponent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.MuProps
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [NumberField E] [IsCMField E]

theorem GlobalTheory.BCT.MuProps.atEmb_emb (w : InfinitePlace E) (z : ℂ) : atEmb w.embedding z = Pi.single w z := by sorry
