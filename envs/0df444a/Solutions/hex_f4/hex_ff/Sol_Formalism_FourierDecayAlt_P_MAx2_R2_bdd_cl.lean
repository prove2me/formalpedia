-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.bdd_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:21:10.055452+00:00
-- url     : https://prove2.me/submissions/e8037f1a-3e25-463c-a024-89290d23b4ba

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_e0.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_mul
import Theorems.hex_98.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_one
import Theorems.hex_cd.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_kap
import Theorems.hex_ed.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Dr0
import Theorems.hex_44.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Drb0
import Theorems.hex_e4.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Dri0
import Theorems.hex_c9.hex_ad.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Drbi0
import Theorems.hex_5f.hex_76.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_z_act
import Theorems.hex_68.hex_19.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_zb_act
import Theorems.hex_e8.hex_9a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_zi_act
import Theorems.hex_2e.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_zbi_act
import Theorems.hex_b8.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_const_cl
import Theorems.hex_3e.hex_90.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_SS_const
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable (b : ℕ)
variable {b}
variable {L : LevelData (A (Pb b) (DQ (Pb b))) 0} (hL : IsModelLevel (Pb b) (DQ (Pb b)) L)
include hL
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution {a} (ha : a ∈ Submonoid.closure (bddSet (Pb b) L)) :
    ∀ {K} {f : M.Ty (Pb b) → S (Pb b).TT} (hf : ∀ π, Cl K (f π)) (π), Cl K (actA (Pb b) a f π) := by
  obtain ⟨-, -, -, -, -, -, hz, hzi, hzb, hzbi, hg, hgi, hn, hns, -⟩ := hL
  induction ha using Submonoid.closure_induction with
  | one => intro K f hf π; rw [act_one]; exact hf π
  | mul x y _ _ ihx ihy => intro K f hf π; rw [act_mul]; exact ihx (ihy hf) π
  | mem x hx =>
    intro K f hf π
    rcases hx with (((rfl | rfl | rfl | rfl) | ⟨g, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
    · rw [hzi, zi_act]; exact (hf π).mzi.up.cast (by ring)
    · rw [hzbi, zbi_act]; exact (hf π).mzbi.up.cast (by ring)
    · rw [LevelData.D, LevelData.Dbi, Dr0, Drbi0, one_mul, mul_one, hz, hzbi, act_mul, z_act, zbi_act]
      exact (hf π).mzbi.mz.cast (by ring)
    · rw [LevelData.Db, LevelData.Di, Drb0, Dri0, one_mul, mul_one, hzb, hzi, act_mul, zb_act, zi_act]
      exact (hf π).mzi.mzb.cast (by ring)
    · rw [act_kap]; exact (hf π).smul _
    · simp only []
      rw [Drb0, Dri0, one_mul, one_mul]; exact const_cl _ (SS_const i) hf π
    · simp only []
      rw [Drb0, Dri0, one_mul, one_mul]
      refine const_cl _ (fun π π' => ?_) hf π
      obtain ⟨c, hc⟩ := SS_const (b := b) i π' π
      exact ⟨star c, by rw [Matrix.star_apply, hc, algebraMap_star_comm]⟩
end Formalism.FourierDecayAlt.P.MAx2.R2
