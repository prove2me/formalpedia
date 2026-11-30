-- Prove2me | Theorems.hex_15.hex_42.Thm_GlobalTheory_Harm_surjective_mulVecLin_of
-- name    : GlobalTheory.Harm.surjective_mulVecLin_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:49:27.94389+00:00
-- url     : https://prove2.me/theorems/15424b8d-5735-4be5-bcad-920c083af308
-- title:
--   Harm: surjective mul Vec Lin of
-- statement:
--   The Harm construction uses the surjective mul Vec Lin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L111-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L111-L118

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {κ ι ι' : Type*} [Fintype κ]

theorem GlobalTheory.Harm.surjective_mulVecLin_of [Finite ι] {ε : ι → κ → K} (hε : LinearIndependent K ε) :
    Function.Surjective (Matrix.of ε).mulVecLin := by sorry
