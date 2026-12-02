-- Prove2me | Theorems.hex_35.hex_a0.Thm_GlobalTheory_T_exists_preservesFilteredColimits_iso_on_finiteType
-- name    : GlobalTheory.T.exists_preservesFilteredColimits_iso_on_finiteType
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:27:46.513397+00:00
-- url     : https://prove2.me/theorems/35a042a3-3186-5cd1-89e1-6b8c17b6577f
-- title:
--   T: exists preserves Filtered Colimits iso on finite Type
-- statement:
--   The T construction uses the exists preserves Filtered Colimits iso on finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreservesFilteredColimitsIsoOnFiniteTypeStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreservesFilteredColimitsIsoOnFiniteTypeStatement.lean#L6-L10

import Mathlib
import Definitions.hex_60.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreservesFilteredColimitsIsoOnFiniteType
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_ca.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreservesFilteredColimitsIsoOnFiniteTypeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_preservesFilteredColimits_iso_on_finiteType : ∀ (𝒜 : Type 2) [Category.{1} 𝒜] [HasColimitsOfSize.{1, 1} 𝒜] (M : CommRingCat.{0} ⥤ 𝒜), ∃ (N : CommRingCat.{0} ⥤ 𝒜) (ε : N ⟶ M), PreservesFilteredColimitsOfSize.{0, 0} N ∧ ∀ A : CommRingCat.{0}, Algebra.FiniteType ℤ A → IsIso (ε.app A) := by sorry
