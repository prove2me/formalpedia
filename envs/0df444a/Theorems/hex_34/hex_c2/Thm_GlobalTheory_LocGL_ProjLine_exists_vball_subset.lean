-- Prove2me | Theorems.hex_34.hex_c2.Thm_GlobalTheory_LocGL_ProjLine_exists_vball_subset
-- name    : GlobalTheory.LocGL.ProjLine.exists_vball_subset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:35:43.973528+00:00
-- url     : https://prove2.me/theorems/34c23a59-381a-5dae-9529-ba21ded8ea5e
-- title:
--   Proj Line: exists vball subset
-- statement:
--   The Proj Line construction uses the exists vball subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqSumBallFn.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqSumBallFn.lean#L57-L65

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel OnePoint
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k]
variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocGL.ProjLine.exists_vball_subset {U : Set k} (hU : U ∈ nhds (0 : k)) :
    ∃ r : k, r ≠ 0 ∧ ∀ x, valuation k x ≤ valuation k r → x ∈ U := by sorry
