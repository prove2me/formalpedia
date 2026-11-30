-- Prove2me | Theorems.hex_1c.hex_00.Thm_GlobalTheory_CycRing_mem_range_of_step
-- name    : GlobalTheory.CycRing.mem_range_of_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:42:15.0798+00:00
-- url     : https://prove2.me/theorems/1c00cd11-9407-55ad-b246-34ab9ae1aeac
-- title:
--   Cyc Ring: mem range of step
-- statement:
--   The Cyc Ring construction uses the mem range of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomic.lean#L40-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomic.lean#L40-L68

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CycRing
open scoped LaurentSeries PowerSeries
open PowerSeries GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare GlobalTheory.PsiShiftProof
variable {k : Type} [Field k]

theorem GlobalTheory.CycRing.mem_range_of_step (σ : k⟦X⟧ →ₐ[k] k⟦X⟧) (h : X ∣ σ X) (S : k⟦X⟧ → Prop)
    (hS : ∀ b, S b → ∃ (c : k) (b' : k⟦X⟧), S b' ∧ b = C c + σ X * b') (b : k⟦X⟧) (hb : S b) :
    ∃ a, σ a = b := by sorry
