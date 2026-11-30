-- Prove2me | Theorems.hex_42.hex_1f.Thm_BookProof_ChapterAbelianClassificationList_vonNeumann_abelian_classification_list
-- name    : BookProof.ChapterAbelianClassificationList.vonNeumann_abelian_classification_list
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T20:09:06.752224+00:00
-- url     : https://prove2.me/theorems/421f1657-576b-4987-9587-5cf34905767e
-- title:
--   `BookProof.ChapterAbelianClassificationList.vonNeumann_abelian_classification_list` : (atomSet mu).Countable ∧ ((mu (atomSet mu)ᶜ = 0 ∧ (atomSet mu).Finite) ∨ (mu (atomSet mu)ᶜ = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAbelianClassificationList`.
--
--   `BookProof.ChapterAbelianClassificationList.vonNeumann_abelian_classification_list` : (atomSet mu).Countable ∧ ((mu (atomSet mu)ᶜ = 0 ∧ (atomSet mu).Finite) ∨ (mu (atomSet mu)ᶜ = 0 ∧ (atomSet mu).Infinite ∧ Nonempty (atomSet mu ≃ ℕ)) ∨ (mu (atomSet mu) = 0 ∧ atomSet mu = ∅) ∨ (mu (atomSet mu) ≠ 0 ∧ mu (atomSet mu)ᶜ ≠ 0 ∧ (atomSet mu).Finite) ∨ (mu (atomSet mu) ≠ 0 ∧ mu (atomSet mu)ᶜ ≠ 0 ∧ (atomSet mu).Infinite ∧ Nonempty (atomSet mu ≃ ℕ)))
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAbelianClassificationList.vonNeumann_abelian_classification_list`.

-- Generated from ChapterAbelianClassificationList.lean — theorem BookProof.ChapterAbelianClassificationList.vonNeumann_abelian_classification_list
import Definitions.hex_58.hex_69.Def_ChapterMeasureAtomicDiffuse
import Definitions.hex_8d.hex_72.Def_ChapterAtomicDiagonalModel
import Definitions.hex_e2.hex_08.Def_ChapterDiffuseUnitaryModel
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_2a.hex_3c.Def_ChapterLpRestrictSplit
import Definitions.hex_09.hex_26.Def_ChapterLpScaleMeasure
import Mathlib
import Definitions.hex_f1.hex_73.Def_ChapterAbelianClassificationList
open BookProof.ChapterAbelianClassificationList


noncomputable section

open MeasureTheory ProbabilityTheory


open BookProof.ChapterMeasureAtomicDiffuse BookProof.ChapterAtomicDiagonalModel
open BookProof.ChapterDiffuseUnitaryModel BookProof.ChapterLinftyMultiplication
open BookProof.ChapterLpRestrictSplit BookProof.ChapterLpScaleMeasure

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable (nu : Measure ℝ) [IsFiniteMeasure nu] [NullSingletonClass nu]
variable (mu : Measure ℝ) [IsProbabilityMeasure mu]

theorem BookProof.ChapterAbelianClassificationList.vonNeumann_abelian_classification_list :
    (atomSet mu).Countable ∧
      ((mu (atomSet mu)ᶜ = 0 ∧ (atomSet mu).Finite) ∨
        (mu (atomSet mu)ᶜ = 0 ∧ (atomSet mu).Infinite ∧
          Nonempty (atomSet mu ≃ ℕ)) ∨
        (mu (atomSet mu) = 0 ∧ atomSet mu = ∅) ∨
        (mu (atomSet mu) ≠ 0 ∧ mu (atomSet mu)ᶜ ≠ 0 ∧ (atomSet mu).Finite) ∨
        (mu (atomSet mu) ≠ 0 ∧ mu (atomSet mu)ᶜ ≠ 0 ∧ (atomSet mu).Infinite ∧
          Nonempty (atomSet mu ≃ ℕ))) := by sorry
