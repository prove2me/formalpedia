-- Prove2me | Theorems.hex_1a.hex_c7.Thm_GlobalTheory_CompanionTheory_AvgFree_Shear_isOpen_tupIn
-- name    : GlobalTheory.CompanionTheory.AvgFree.Shear.isOpen_tupIn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:03:53.477268+00:00
-- url     : https://prove2.me/theorems/1ac7a6ac-01ff-5df7-8cb9-3821999fce01
-- title:
--   Shear: is Open tup In
-- statement:
--   The Shear construction uses the is Open tup In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderConjugationStable.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderConjugationStable.lean#L83-L89

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_3d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderConjugationStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.Shear
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]

theorem GlobalTheory.CompanionTheory.AvgFree.Shear.isOpen_tupIn [TopologicalSpace (R ⊗[F] E)] {M n : ℕ} {L : Set (R ⊗[F] E)} (hL : IsOpen L) :
    IsOpen (tupIn (M := M) (n := n) R L) := by sorry
