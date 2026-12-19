-- Prove2me | Theorems.hex_43.hex_4b.Thm_UpperTheory_exists_hilbertBasis_prj_eigenvectors_of_isCompactOperator
-- name    : UpperTheory.exists_hilbertBasis_prj_eigenvectors_of_isCompactOperator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:34:48.882728+00:00
-- url     : https://prove2.me/theorems/434bcb1b-a4f8-58dd-86aa-2ba33934576d
-- title:
--   Upper Theory: exists hilbert Basis prj eigenvectors of is Compact Operator
-- statement:
--   The Upper Theory construction uses the exists hilbert Basis prj eigenvectors of is Compact Operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsHilbertBasisPrjEigenvectorsOfIsCompactOper.lean#L7-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsHilbertBasisPrjEigenvectorsOfIsCompactOper.lean#L7-L39

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_ad.hex_24.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsHilbertBasisPrjEigenvectorsOfIsCompactOper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C

theorem UpperTheory.exists_hilbertBasis_prj_eigenvectors_of_isCompactOperator :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (W : Submodule ℂ H) (A : H →L[ℂ] H), IsClosed (W : Set H) → IsSelfAdjoint A → (∀ v ∈ W, A v ∈ W) → IsCompactOperator (A ∘L prj W) → ∃ (s : Set H) (b : HilbertBasis s ℂ H), ∀ i, ∃ μ : ℝ, A (prj W (b i)) = (μ : ℂ) • prj W (b i) := by sorry
