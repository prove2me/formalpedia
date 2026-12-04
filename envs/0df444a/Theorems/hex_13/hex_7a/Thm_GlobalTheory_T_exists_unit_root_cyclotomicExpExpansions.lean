-- Prove2me | Theorems.hex_13.hex_7a.Thm_GlobalTheory_T_exists_unit_root_cyclotomicExpExpansions
-- name    : GlobalTheory.T.exists_unit_root_cyclotomicExpExpansions
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:30:37.563127+00:00
-- url     : https://prove2.me/theorems/137a8821-d0c7-5724-8c77-28225f6d081f
-- title:
--   T: exists unit root cyclotomic Exp Expansions
-- statement:
--   The T construction uses the exists unit root cyclotomic Exp Expansions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitRootCyclotomicExpExpansionsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitRootCyclotomicExpExpansionsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c5.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitRootCyclotomicExpExpansions
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_81.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitRootCyclotomicExpExpansionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_unit_root_cyclotomicExpExpansions : ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l), l ≠ 2 → (∃ ζ : ↥LL.1, IsPrimitiveRoot ζ l) → ∃ (u : ℤ_[l]ˣ) (c : ℤ_[l]) (ζ : ↥(OL LL)) (jj : ℕ → PowerSeries ↥(OL LL) →+* PowerSeries ↥LL.1), (u : ℤ_[l]) = 1 + (l : ℤ_[l]) * c ∧ IsUnit c ∧ IsPrimitiveRoot ζ l ∧ ζ - 1 ∈ maximalIdeal ↥(OL LL) ∧ ∀ b ∈ Finset.Ioo 0 l, IsLocExp l ↥(OL LL) ↥LL.1 (OL LL).val.toRingHom (ζ ^ b - 1) (u : ℤ_[l]) (jj b) ∧ IsExpAt (OL LL).val.toRingHom (ζ ^ b) (jj b) := by sorry
