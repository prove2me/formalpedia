-- Prove2me | Theorems.hex_00.hex_88.Thm_GlobalTheory_StableLatCount_exists_smul_mem_finset_of_span_eq_top
-- name    : GlobalTheory.StableLatCount.exists_smul_mem_finset_of_span_eq_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T20:22:45.442857+00:00
-- url     : https://prove2.me/theorems/00880bd8-f649-4bec-9593-87f520313b66
-- title:
--   Stable Lat Count: exists smul mem finset of span eq top
-- statement:
--   The Stable Lat Count construction uses the exists smul mem finset of span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeHomSubmoduleFgAndSpanEqTop.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeHomSubmoduleFgAndSpanEqTop.lean#L31-L44

import Definitions.hex_c3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdEApply
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeHomSubmoduleFgAndSpanEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma GlobalTheory.StableLatCount Polynomial
noncomputable section
open GlobalTheory GlobalTheory.StableLatCount

theorem GlobalTheory.StableLatCount.exists_smul_mem_finset_of_span_eq_top (O : Type) [CommRing O] [IsDomain O] (E : Type) [Field E]
    [Algebra O E] [IsFractionRing O E] {A : Type} [AddCommGroup A] [Module E A] [Module O A]
    [IsScalarTower O E A] (M : Submodule O A) (hM : Submodule.span E (M : Set A) = ⊤) (t : Finset A) :
    ∃ d ∈ nonZeroDivisors O, ∀ a ∈ t, d • a ∈ M := by sorry
