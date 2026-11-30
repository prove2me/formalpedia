-- Prove2me | Theorems.hex_2a.hex_12.Thm_GlobalTheory_ClassCount_exists_bounded_basis
-- name    : GlobalTheory.ClassCount.exists_bounded_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:12:14.278798+00:00
-- url     : https://prove2.me/theorems/2a12d176-27c0-52ba-af1e-185ad7bd54ef
-- title:
--   Class Count: exists bounded basis
-- statement:
--   The Class Count construction uses the exists bounded basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L244-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L244-L258

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}

theorem GlobalTheory.ClassCount.exists_bounded_basis {S : HermForm K r} {L : Submodule (𝓞 K) (Fin r → K)}
    (hL : IsLattice L) (hsd : IsSelfDual S L) :
    ∃ v : Fin r → Fin r → K, (∀ i, v i ∈ L) ∧ LinearIndependent K v ∧
      ∀ (σ : K →+* ℂ) (i k : Fin r), ‖σ (S.h (v i) (v k))‖ ≤
        (2 * fdeg K * r : ℝ) ^ 4 * dE K ^ 2 / (4 * fdeg K) := by sorry
