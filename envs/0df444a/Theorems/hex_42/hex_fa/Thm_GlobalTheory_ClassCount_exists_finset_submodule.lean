-- Prove2me | Theorems.hex_42.hex_fa.Thm_GlobalTheory_ClassCount_exists_finset_submodule
-- name    : GlobalTheory.ClassCount.exists_finset_submodule
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:44:16.560677+00:00
-- url     : https://prove2.me/theorems/42fab675-ee80-5995-bce2-f87850685899
-- title:
--   Class Count: exists finset submodule
-- statement:
--   The Class Count construction uses the exists finset submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L264-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L264-L296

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

theorem GlobalTheory.ClassCount.exists_finset_submodule {R : Type} [CommRing R] [IsDedekindDomain R] {r : ℕ}
    (N : Matrix (Fin r) (Fin r) R) (hN : N.det ≠ 0)
    [Finite ((Fin r → R) ⧸ LinearMap.range N.vecMulLinear)] :
    ∃ T : Finset (Submodule R (Fin r → R)),
      T.card ≤ Nat.card ((Fin r → R) ⧸ LinearMap.range N.vecMulLinear) ^ r ∧
      ∀ P, LinearMap.range N.vecMulLinear ≤ P → P ∈ T := by sorry
