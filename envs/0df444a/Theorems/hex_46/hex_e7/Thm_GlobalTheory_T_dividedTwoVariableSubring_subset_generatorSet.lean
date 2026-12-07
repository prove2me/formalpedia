-- Prove2me | Theorems.hex_46.hex_e7.Thm_GlobalTheory_T_dividedTwoVariableSubring_subset_generatorSet
-- name    : GlobalTheory.T.dividedTwoVariableSubring_subset_generatorSet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:04.670579+00:00
-- url     : https://prove2.me/theorems/46e76266-ec88-5aa0-ab9b-733240ef2a58
-- title:
--   T: divided Two Variable Subring subset generator Set
-- statement:
--   The T construction uses the divided Two Variable Subring subset generator Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedTwoVariableSubringSubsetGeneratorSetStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedTwoVariableSubringSubsetGeneratorSetStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSet
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dividedTwoVariableSubring_subset_generatorSet : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∀ F ∈ PPd t K e, F ∈ PPSet t K e := by sorry
