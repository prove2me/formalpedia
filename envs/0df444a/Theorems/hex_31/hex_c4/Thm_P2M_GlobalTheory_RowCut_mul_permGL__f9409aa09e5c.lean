-- Prove2me | Theorems.hex_31.hex_c4.Thm_P2M_GlobalTheory_RowCut_mul_permGL__f9409aa09e5c
-- name    : P2M_GlobalTheory_RowCut_mul_permGL__f9409aa09e5c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:12.596949+00:00
-- url     : https://prove2.me/theorems/31c414b7-6c78-5dfe-a4c1-652edb93bc7f
-- title:
--   P2 M Global Theory Row Cut mul perm GL  f9409aa09e5c: P2 M Global Theory Row Cut mul perm GL  f9409aa09e5c
-- statement:
--   The P2 M Global Theory Row Cut mul perm GL  f9409aa09e5c construction uses the P2 M Global Theory Row Cut mul perm GL  f9409aa09e5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L133-L136

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Topology Matrix
noncomputable section
open GlobalTheory GlobalTheory.RowCut
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n m : ℕ}
variable {Y : Type} [TopologicalSpace Y]

theorem P2M_GlobalTheory_RowCut_mul_permGL__f9409aa09e5c (σ : Equiv.Perm (Fin (m + 1))) (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k) :
    X * ((permGL' σ : GL (Fin (m + 1)) k) : Matrix (Fin (m + 1)) (Fin (m + 1)) k) = X.submatrix id σ.symm := by sorry

alias «GlobalTheory».«RowCut».«mul_permGL'» := P2M_GlobalTheory_RowCut_mul_permGL__f9409aa09e5c
