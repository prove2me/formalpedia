-- Prove2me | Theorems.hex_45.hex_27.Thm_GlobalTheory_PtEx_at_ptOf_of_relevant
-- name    : GlobalTheory.PtEx.at_ptOf_of_relevant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:23:15.829507+00:00
-- url     : https://prove2.me/theorems/45274c96-69e2-5351-8986-185eecd9858d
-- title:
--   Pt Ex: at pt Of of relevant
-- statement:
--   The Pt Ex construction uses the at pt Of of relevant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L478-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L478-L481

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
open Formalism.BasicNotions
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word}

theorem GlobalTheory.PtEx.at_ptOf_of_relevant (t : RecTerm D u u') (hR : t.relevant) (hG : t.G ≠ 0) : t.At t.ptOf := by sorry
