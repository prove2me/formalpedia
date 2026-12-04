-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.mulmat_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:57:55.536154+00:00
-- url     : https://prove2.me/submissions/ff1a1cb5-7dba-43e2-b64c-1b586af253ea

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_ed.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Dr0
import Theorems.hex_44.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Drb0
import Theorems.hex_e4.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Dri0
import Theorems.hex_c9.hex_ad.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Drbi0
import Theorems.hex_a9.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Dr0
import Theorems.hex_16.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Drb0
import Theorems.hex_6f.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Dri0
import Theorems.hex_84.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Drbi0
import Theorems.hex_db.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_good_const
import Theorems.hex_44.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_good_zi
import Theorems.hex_76.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_good_zbi
import Theorems.hex_15.hex_db.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_good_zzbi
import Theorems.hex_18.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_good_zbzi
import Theorems.hex_c7.hex_18.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_entry_alg
import Theorems.hex_96.hex_6f.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_entry_zero
import Theorems.hex_0d.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_mulmat_diag
import Theorems.hex_74.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_mulmat_mul
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one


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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
variable {k : ℕ} {T T' : ℝ} {uu uu' : ℕ → ℝ}
local notation "PP" => Pz k T T' uu uu'
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution {L : LevelData (A PP (DQ PP)) 0} (hL : IsModelLevel PP (DQ PP) L) (hτ : 0 ≤ (PP).TT)
    {δ : ℝ} (hδ : 0 < δ) {b : A PP (DQ PP)} (hb : b ∈ Submonoid.closure (bddSet PP L)) : MulMat δ b := by
  obtain ⟨-, -, -, -, -, -, hz, hzi, hzb, hzbi, hg, hgi, hn, hns, -⟩ := hL
  induction hb using Submonoid.closure_induction with
  | one =>
    rw [← Matrix.diagonal_one]
    exact mulmat_diag hτ δ _ fun π => ⟨1, by simpa using good_const hτ δ 1, fun g => by rw [one_mul]; rfl⟩
  | mul x y _ _ ihx ihy => exact mulmat_mul hτ ihx ihy
  | mem x hx =>
    rcases hx with (((rfl | rfl | rfl | rfl) | ⟨g, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
    · rw [hzi]
      show MulMat δ (Matrix.scalar _ (DQ PP).ziP)
      rw [Matrix.scalar_apply]
      exact mulmat_diag hτ δ _ fun _ => ⟨zi, good_zi hτ hδ, fun g => rfl⟩
    · rw [hzbi]
      show MulMat δ (Matrix.scalar _ (DQ PP).zbiP)
      rw [Matrix.scalar_apply]
      exact mulmat_diag hτ δ _ fun _ => ⟨zbi, good_zbi hτ hδ, fun g => rfl⟩
    · rw [LevelData.D, LevelData.Dbi, Dr0, Drbi0, one_mul, mul_one, hz, hzbi]
      show MulMat δ (Matrix.scalar _ (DQ PP).zP * Matrix.scalar _ (DQ PP).zbiP)
      rw [← map_mul, Matrix.scalar_apply]
      exact mulmat_diag hτ δ _ fun _ => ⟨z * zbi, good_zzbi hτ δ, fun g => by
        show (z : S (PP).TT) * (zbi * g) = z * zbi * g
        rw [mul_assoc]⟩
    · rw [LevelData.Db, LevelData.Di, Drb0, Dri0, one_mul, mul_one, hzb, hzi]
      show MulMat δ (Matrix.scalar _ (DQ PP).zbP * Matrix.scalar _ (DQ PP).ziP)
      rw [← map_mul, Matrix.scalar_apply]
      exact mulmat_diag hτ δ _ fun _ => ⟨zb * zi, good_zbzi hτ δ, fun g => by
        show (zb : S (PP).TT) * (zi * g) = zb * zi * g
        rw [mul_assoc]⟩
    · show MulMat δ (Matrix.diagonal fun π => algebraMap ℂ (DQ PP).Pr (g π))
      exact mulmat_diag hτ δ _ fun π => entry_alg hτ δ (g π)
    · dsimp only
      rw [Drb0, Dri0, one_mul, one_mul]
      intro π π'
      simp only [SS, Matrix.of_apply]
      split_ifs
      · exact entry_alg hτ δ _
      · exact entry_zero hτ δ
    · dsimp only
      rw [Drb0, Dri0, one_mul, one_mul]
      intro π π'
      rw [Matrix.star_apply]
      simp only [SS, Matrix.of_apply]
      split_ifs
      · rw [← algebraMap_star_comm]; exact entry_alg hτ δ _
      · rw [star_zero]; exact entry_zero hτ δ
end Formalism.FourierDecayAlt.P.MAx2.J0
