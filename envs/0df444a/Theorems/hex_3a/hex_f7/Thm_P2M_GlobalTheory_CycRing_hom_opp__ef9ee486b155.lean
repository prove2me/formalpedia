-- Prove2me | Theorems.hex_3a.hex_f7.Thm_P2M_GlobalTheory_CycRing_hom_opp__ef9ee486b155
-- name    : P2M_GlobalTheory_CycRing_hom_opp__ef9ee486b155
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:05.557958+00:00
-- url     : https://prove2.me/theorems/3af7401b-c65c-58b8-b08b-8df17cf53421
-- title:
--   P2 M Global Theory Cyc Ring hom opp  ef9ee486b155: P2 M Global Theory Cyc Ring hom opp  ef9ee486b155
-- statement:
--   The P2 M Global Theory Cyc Ring hom opp  ef9ee486b155 construction uses the P2 M Global Theory Cyc Ring hom opp  ef9ee486b155 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomic.lean#L145-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomic.lean#L145-L165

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
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]

theorem P2M_GlobalTheory_CycRing_hom_opp__ef9ee486b155 (σ : k⟦X⟧ →ₐ[k] k⟦X⟧) (t : ℤ_[l]) (h : σ X = onePlusPow k l t - 1) (z : ℤ_[l]) :
    σ (onePlusPow k l z) = onePlusPow k l (t * z) := by sorry

alias «GlobalTheory».«CycRing».«hom_opp'» := P2M_GlobalTheory_CycRing_hom_opp__ef9ee486b155
