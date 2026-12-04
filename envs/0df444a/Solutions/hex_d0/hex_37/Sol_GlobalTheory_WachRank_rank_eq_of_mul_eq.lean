-- Prove2me | solution 1 for GlobalTheory.WachRank.rank_eq_of_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:45:50.55272+00:00
-- url     : https://prove2.me/submissions/4fe9bb4f-0048-4a7d-87f1-ea6264deddcc

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRank
namespace GlobalTheory.WachRank
theorem _root_.solution {κ : Type} [Field κ] {a b : ℕ} (G' : Mx κ a a) (G : Mx κ b b) (X Y : Mx κ a b)
    (hG' : IsUnit G'.det) (hG : IsUnit G.det) (h : G' * X = Y * G) : X.rank = Y.rank := by
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det G' X hG', h, Matrix.rank_mul_eq_left_of_isUnit_det G Y hG]
end GlobalTheory.WachRank
