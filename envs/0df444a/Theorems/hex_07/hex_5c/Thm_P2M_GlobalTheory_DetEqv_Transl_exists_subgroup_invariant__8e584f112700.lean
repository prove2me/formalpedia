-- Prove2me | Theorems.hex_07.hex_5c.Thm_P2M_GlobalTheory_DetEqv_Transl_exists_subgroup_invariant__8e584f112700
-- name    : P2M_GlobalTheory_DetEqv_Transl_exists_subgroup_invariant__8e584f112700
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:22:09.426135+00:00
-- url     : https://prove2.me/theorems/075c995f-7d06-504f-8fe9-f5c2e1ad118b
-- title:
--   P2 M Global Theory Det Eqv Transl exists subgroup invariant  8e584f112700: P2 M Global Theory Det Eqv Transl exists subgroup invariant  8e584f112700
-- statement:
--   The P2 M Global Theory Det Eqv Transl exists subgroup invariant  8e584f112700 construction uses the P2 M Global Theory Det Eqv Transl exists subgroup invariant  8e584f112700 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L50-L70

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl
variable {A Z : Type*} [TopologicalSpace Z] [AddCommGroup A] [TopologicalSpace A]
variable [IsTopologicalAddGroup A]

theorem P2M_GlobalTheory_DetEqv_Transl_exists_subgroup_invariant__8e584f112700
    (hbasis : ∀ V ∈ 𝓝 (0 : A), ∃ U : AddSubgroup A, IsOpen (U : Set A) ∧ IsCompact (U : Set A) ∧ (U : Set A) ⊆ V)
    {G : A × Z → ℂ} (hG : G ∈ SB (A × Z)) :
    ∃ U : AddSubgroup A, IsOpen (U : Set A) ∧ IsCompact (U : Set A) ∧
      ∀ u ∈ U, ∀ y : A × Z, G (y.1 + u, y.2) = G y := by sorry

alias «GlobalTheory».«DetEqv».«Transl».«exists_subgroup_invariant'» := P2M_GlobalTheory_DetEqv_Transl_exists_subgroup_invariant__8e584f112700
