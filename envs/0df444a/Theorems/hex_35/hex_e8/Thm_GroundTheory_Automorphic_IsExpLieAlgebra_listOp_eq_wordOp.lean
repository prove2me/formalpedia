-- Prove2me | Theorems.hex_35.hex_e8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_eq_wordOp
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.listOp_eq_wordOp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:52.932851+00:00
-- url     : https://prove2.me/theorems/35e8b6ca-175a-551a-bbe4-086c11434516
-- title:
--   Is Exp Lie Algebra: list Op eq word Op
-- statement:
--   The Is Exp Lie Algebra construction uses the list Op eq word Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/GL2BumpFunctions/ParametrixLie.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/GL2BumpFunctions/ParametrixLie.lean#L41-L49

import Mathlib
import Definitions.hex_18.hex_fd.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_Parametrix
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_d2.hex_be.Def_GroundTheory_AutomorphicForms_DixmierMalliavinHaarCoord
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.listOp_eq_wordOp (L : List 𝔤) (v : E) :
    h.listOp π L v = h.wordOp π (fun i : Fin L.length => L[i]) v := by sorry
