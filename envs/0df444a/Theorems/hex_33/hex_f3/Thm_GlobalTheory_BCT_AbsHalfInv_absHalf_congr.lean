-- Prove2me | Theorems.hex_33.hex_f3.Thm_GlobalTheory_BCT_AbsHalfInv_absHalf_congr
-- name    : GlobalTheory.BCT.AbsHalfInv.absHalf_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:15:32.623326+00:00
-- url     : https://prove2.me/theorems/33f38878-e395-58fb-b38f-6af27ce7fc47
-- title:
--   Abs Half Inv: abs Half congr
-- statement:
--   The Abs Half Inv construction uses the abs Half congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfBlockDetIntegralGLInvariant.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfBlockDetIntegralGLInvariant.lean#L41-L45

import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfBlockDetIntegralGLInvariant
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.CtLevel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.AbsHalfInv

theorem GlobalTheory.BCT.AbsHalfInv.absHalf_congr {E : Type} [Field E] [NumberField E] {w : Pl E} {x y : w.adicCompletion E}
    (h : Valued.v x = Valued.v y) : absHalf w x = absHalf w y := by sorry
