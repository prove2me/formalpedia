-- Prove2me | Theorems.hex_14.hex_45.Thm_GlobalTheory_PsType_MinorMul_isUnit_of_isUnit_mk
-- name    : GlobalTheory.PsType.MinorMul.isUnit_of_isUnit_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:29.816185+00:00
-- url     : https://prove2.me/theorems/144518da-119d-4ea3-acc7-3921c317646e
-- title:
--   Minor Mul: is Unit of is Unit mk
-- statement:
--   The Minor Mul construction uses the is Unit of is Unit mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeadingPrincipalMinorMulModConductor.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeadingPrincipalMinorMulModConductor.lean#L37-L50

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_b5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
open GlobalTheory GlobalTheory.PsType GlobalTheory.PsType.MinorMul
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PsType.MinorMul.isUnit_of_isUnit_mk {R : Type*} [CommRing R] [IsLocalRing R] {I : Ideal R} (hI : I ≠ ⊤) {x : R}
    (hx : IsUnit (Ideal.Quotient.mk I x)) : IsUnit x := by sorry
