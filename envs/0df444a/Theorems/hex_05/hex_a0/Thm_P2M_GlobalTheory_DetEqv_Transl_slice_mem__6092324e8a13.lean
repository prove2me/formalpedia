-- Prove2me | Theorems.hex_05.hex_a0.Thm_P2M_GlobalTheory_DetEqv_Transl_slice_mem__6092324e8a13
-- name    : P2M_GlobalTheory_DetEqv_Transl_slice_mem__6092324e8a13
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:21.501442+00:00
-- url     : https://prove2.me/theorems/05a06a90-864a-5e7b-899d-dd534218e59f
-- title:
--   P2 M Global Theory Det Eqv Transl slice mem  6092324e8a13: P2 M Global Theory Det Eqv Transl slice mem  6092324e8a13
-- statement:
--   The P2 M Global Theory Det Eqv Transl slice mem  6092324e8a13 construction uses the P2 M Global Theory Det Eqv Transl slice mem  6092324e8a13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L30-L32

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
omit [AddCommGroup A]

theorem P2M_GlobalTheory_DetEqv_Transl_slice_mem__6092324e8a13 {G : A × Z → ℂ} (hG : G ∈ SB (A × Z)) (c : A) : (fun z => G (c, z)) ∈ SB Z := by sorry

alias «GlobalTheory».«DetEqv».«Transl».«slice_mem'» := P2M_GlobalTheory_DetEqv_Transl_slice_mem__6092324e8a13
