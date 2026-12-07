-- Prove2me | Theorems.hex_0f.hex_de.Thm_GlobalTheory_T_C_mem_deltaCommuteLocusSubring_of_isHausdorff
-- name    : GlobalTheory.T.C_mem_deltaCommuteLocusSubring_of_isHausdorff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:23:21.104338+00:00
-- url     : https://prove2.me/theorems/0fdeaf6e-6eb1-54ac-9706-c02ef1446fa8
-- title:
--   T: C mem delta Commute Locus Subring of is Hausdorff
-- statement:
--   The T construction uses the C mem delta Commute Locus Subring of is Hausdorff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorffStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorffStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ce.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorff
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_66.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.C_mem_deltaCommuteLocusSubring_of_isHausdorff : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (C : Type) [CommRing C] (DC : Delta l C) (J : Ideal C), (l : C) ∈ J → IsHausdorff J C → ∀ σ : (Wq l a)⟦X⟧ →+* C, ∀ w : Wq l a, PowerSeries.C w ∈ δLocus (deltaS l a) DC σ := by sorry
