-- Prove2me | Theorems.hex_25.hex_a9.Thm_GlobalTheory_WachMap_mul_eq_of_inc
-- name    : GlobalTheory.WachMap.mul_eq_of_inc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:13:45.329573+00:00
-- url     : https://prove2.me/theorems/25a940c8-6d9e-5d83-856b-02ffb5e20c77
-- title:
--   Wach Map: mul eq of inc
-- statement:
--   The Wach Map construction uses the mul eq of inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWachModuleMapMatrixReductionComm.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWachModuleMapMatrixReductionComm.lean#L76-L86

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWachModuleMapMatrixReductionComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachMap

theorem GlobalTheory.WachMap.mul_eq_of_inc {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (hl : l ≠ 2) {n n' : ℕ}
    (P : Mx O⟦X⟧ n n) (P' : Mx O⟦X⟧ n' n') (A A' : Mx O⟦X⟧ n' n)
    (h : ∀ j k, ∑ m, inc l O (P m k) * inc l O (A j m) = ∑ m, inc l O (A' m k) * inc l O (P' j m)) :
    P' * A' = A * P := by sorry
