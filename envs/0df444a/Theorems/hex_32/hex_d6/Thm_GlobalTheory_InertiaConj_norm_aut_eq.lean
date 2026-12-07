-- Prove2me | Theorems.hex_32.hex_d6.Thm_GlobalTheory_InertiaConj_norm_aut_eq
-- name    : GlobalTheory.InertiaConj.norm_aut_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:58.469019+00:00
-- url     : https://prove2.me/theorems/32d64681-acd0-5dc7-9660-28219c7c4931
-- title:
--   Inertia Conj: norm aut eq
-- statement:
--   The Inertia Conj construction uses the norm aut eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaConjMem.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaConjMem.lean#L7-L10

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_62.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.BKGal GlobalTheory.Per
open GlobalTheory GlobalTheory.InertiaConj

theorem GlobalTheory.InertiaConj.norm_aut_eq {l : ℕ} [Fact l.Prime] (τ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (x : PadicAlgCl l) :
    ‖τ x‖ = ‖x‖ := by sorry
