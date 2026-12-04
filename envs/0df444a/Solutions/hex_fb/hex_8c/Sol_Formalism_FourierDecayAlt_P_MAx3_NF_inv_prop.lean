-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.inv_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:42:44.818168+00:00
-- url     : https://prove2.me/submissions/1e963af6-d5d6-4d6c-980a-524220af8648

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_8b.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_Bm_mem
import Theorems.hex_35.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_bounded_sub_base_algebra
import Theorems.hex_ea.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_ptMat_mul
import Theorems.hex_64.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_ptMat_one
import Theorems.hex_36.hex_b7.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_Bi_mul
import Theorems.hex_45.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_Bi_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} (hTT : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
include hTT hL
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (w : List ℝ) (N : ℕ) (h : Iota P N = Iota P w.length) (ω : Qp P.r P.TT) (v : Iota P N → ℂ)
    (i : Iota P N) :
    ∑ x, ptMat P (Bi P l L w) ω (cast h i) (cast h x) * ∑ k, ptMat P (Bm P l L w) ω (cast h x) (cast h k) * v k =
      v i := by
  classical
  have hB := Bm_mem (l := l) hTT.le hL w
  have hBi := Bi_mem (l := l) hTT.le hL w
  have hUS : ∀ b : Wd.SlopeTestRemainingChoices (Fin w.length) (A P (DQ P)), b ∈ UB P L (Fin w.length) → b ∈ G.BlockMatrixAlgebra P (Fin w.length) :=
    fun b hb e e' => bounded_sub_base_algebra hTT hL (hb e e')
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ k : Iota P N, ∑ x : Iota P N, ptMat P (Bi P l L w) ω (cast h i) (cast h x) *
      (ptMat P (Bm P l L w) ω (cast h x) (cast h k) * v k) = if i = k then v k else 0 := by
    intro k
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [show (∑ x : Iota P N, ptMat P (Bi P l L w) ω (cast h i) (cast h x) *
        ptMat P (Bm P l L w) ω (cast h x) (cast h k)) = ∑ x' : Iota P w.length,
          ptMat P (Bi P l L w) ω (cast h i) x' * ptMat P (Bm P l L w) ω x' (cast h k) from
      Fintype.sum_equiv (Equiv.cast h) _ _ (fun x => rfl)]
    rw [← ptMat_mul P _ _ (hUS _ hBi) (hUS _ hB), Bi_mul, ptMat_one]
    by_cases hik : i = k
    · subst hik; simp
    · rw [if_neg (fun h' => hik ((cast_inj h).1 h')), if_neg hik, zero_mul]
  simp only [key]
  simp
end Formalism.FourierDecayAlt.P.MAx3.NF
