-- Prove2me | Theorems.hex_35.hex_07.Thm_P2M_GlobalTheory_SmGL_DepthZero_conj_mem_KOne__37188d9f8660
-- name    : P2M_GlobalTheory_SmGL_DepthZero_conj_mem_KOne__37188d9f8660
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:56.580381+00:00
-- url     : https://prove2.me/theorems/350722e7-8719-5930-9edc-255f64d8ea28
-- title:
--   P2 M Global Theory Sm GL Depth Zero conj mem KOne  37188d9f8660: P2 M Global Theory Sm GL Depth Zero conj mem KOne  37188d9f8660
-- statement:
--   The P2 M Global Theory Sm GL Depth Zero conj mem KOne  37188d9f8660 construction uses the P2 M Global Theory Sm GL Depth Zero conj mem KOne  37188d9f8660 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsContractNeZero.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsContractNeZero.lean#L61-L66

import Mathlib
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ContractMultilinearApply
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.DepthZero
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.StepData ValuativeRel
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]

theorem P2M_GlobalTheory_SmGL_DepthZero_conj_mem_KOne__37188d9f8660 {w g : GL n k} (hw : w ∈ KO k n) (hg : g ∈ KOne k n) : w⁻¹ * g * w ∈ KOne k n := by sorry

alias «GlobalTheory».«SmGL».«DepthZero».«conj_mem_KOne₁» := P2M_GlobalTheory_SmGL_DepthZero_conj_mem_KOne__37188d9f8660
