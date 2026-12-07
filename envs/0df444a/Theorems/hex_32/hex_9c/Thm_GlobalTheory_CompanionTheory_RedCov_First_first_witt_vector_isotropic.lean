-- Prove2me | Theorems.hex_32.hex_9c.Thm_GlobalTheory_CompanionTheory_RedCov_First_first_witt_vector_isotropic
-- name    : GlobalTheory.CompanionTheory.RedCov.First.first_witt_vector_isotropic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:41:51.160003+00:00
-- url     : https://prove2.me/theorems/329c7b70-be4d-5f70-9f96-fd4e59612b33
-- title:
--   First: first witt vector isotropic
-- statement:
--   The First construction uses the first witt vector isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionTheoryHeightBound.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionTheoryHeightBound.lean#L69-L73

import Mathlib
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
import Definitions.hex_74.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmallHeightVectorIsotropicStatement
import Definitions.hex_6e.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryPointsHeightBoundCompactStatement
import Definitions.hex_ba.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryPointsHeightBoundFiniteStatement
import Definitions.hex_73.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusSiegelHeightLowerBoundStatement
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.First
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.CompanionTheory.RedCov.First.first_witt_vector_isotropic {r : ℕ} {X Y : Matrix (Fin n) (Fin (r + 1)) E} (hW : IsWittFrame σ J X Y) :
    hE σ J (Xᵀ 0) (Xᵀ 0) = 0 := by sorry
