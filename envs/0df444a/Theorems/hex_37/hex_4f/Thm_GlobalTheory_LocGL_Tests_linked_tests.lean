-- Prove2me | Theorems.hex_37.hex_4f.Thm_GlobalTheory_LocGL_Tests_linked_tests
-- name    : GlobalTheory.LocGL.Tests.linked_tests
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:46:01.767502+00:00
-- url     : https://prove2.me/theorems/374f94cf-5e69-527b-a3a6-56ba13cc22a0
-- title:
--   Tests: linked tests
-- statement:
--   The Tests construction uses the linked tests property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivProdIrrZero.lean#L148-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivProdIrrZero.lean#L148-L168

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.Tests
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.LocGL.Tests.linked_tests (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    (Segment.icc _ (IrrGL.isCusp_ofChar χ hχ) 0 1 (by decide)).Precedes (.icc _ (IrrGL.isCusp_ofChar χ hχ) 1 2 (by decide)) ∧
    ¬ (Segment.icc _ (IrrGL.isCusp_ofChar χ hχ) 0 2 (by decide)).Linked (.icc _ (IrrGL.isCusp_ofChar χ hχ) 1 1 (by decide)) := by sorry
