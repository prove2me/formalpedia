-- Prove2me | Theorems.hex_30.hex_f0.Thm_GlobalTheory_AdmLoc_finiteLength_of_smul_eq_zero
-- name    : GlobalTheory.AdmLoc.finiteLength_of_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:13:58.891922+00:00
-- url     : https://prove2.me/theorems/30f03bce-891d-5c9d-8298-1fefb4891c0e
-- title:
--   Adm Loc: finite Length of smul eq zero
-- statement:
--   The Adm Loc construction uses the finite Length of smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLengthOfSmulEqZero.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLengthOfSmulEqZero.lean#L95-L106

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
open Formalism.WeaklyAdmissibleFiltrations
open scoped Pointwise
variable {O G : Type} [CommRing O] [Group G] {M : Type} [AddCommGroup M] [Module O M]
variable {π : Representation O G M}
variable [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.AdmLoc.finiteLength_of_smul_eq_zero {N : Type} [AddCommGroup N] [Module O N] [Module.Finite O N] {c : O}
    (hc : c ≠ 0) (h : ∀ x : N, c • x = 0) : IsFiniteLength O N := by sorry
