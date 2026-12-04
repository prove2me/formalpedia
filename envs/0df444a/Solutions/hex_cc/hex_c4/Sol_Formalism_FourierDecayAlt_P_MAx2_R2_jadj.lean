-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.jadj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:47:50.090159+00:00
-- url     : https://prove2.me/submissions/d9e1d94f-ff79-4283-86c4-2f77e81318f2

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_3b.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_t1
import Theorems.hex_2e.hex_1a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_adjR
import Theorems.hex_ad.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_first_order_cutoff
import Theorems.hex_e0.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_mul
import Theorems.hex_98.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_one
import Theorems.hex_0d.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Ahat0
import Theorems.hex_7b.hex_76.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Ahatv0
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_ee.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_action
import Theorems.hex_ab.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_variant_action
import Theorems.hex_f5.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_star_action
import Theorems.hex_55.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_R0vs_act
import Theorems.hex_4f.hex_ea.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_word_cl
import Theorems.hex_f4.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_bdd_cl
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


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
theorem _root_.solution {K : ℤ} {j : M.Ty (Pb b) → S (Pb b).TT} (hj : ∀ π, Cl K (j π)) (m : ℕ) (hK : 2 * K + m ≤ -4) :
    JAdj (Pb b) L j m := by
  intro φ ε hε hφ h0 hb β hβ X hX v w hl ha
  have hG : ∀ q, Gq (Pb b) q = Gf (Pb b).TT q.1 := fun q => by simp [Gq, Gf]
  have hφS : toSm (Pb b) (fun q => (φ (Gq (Pb b) q) : ℂ)) = phiS hφ := by
    simp only [hG]
    exact dif_pos (phi_smooth hφ)
  rw [hφS]
  have hv := bdd_cl hL hβ (word_cl hL hj v fun a h => ha a (List.mem_append_left _ h))
  have hw := word_cl hL hj w fun a h => ha a (List.mem_append_right _ h)
  rw [← act_mul] at hv
  have hf : ∀ π, T1 (0 + (K + v.length)) (phiS hφ * actA (Pb b) (β * v.prod) j π) := fun π =>
    (first_order_cutoff (hT b) hφ hε h0 hb).mul (hT b) ((hv π).t1 (hT b))
  have hz : ∀ π (q : Qp 0 (Pb b).TT), Complex.normSq q.1.2 - (Pb b).TT ≤ ε →
      ev (phiS hφ * actA (Pb b) (β * v.prod) j π) q = 0 := fun π q hq => by
    rw [ev_mul]
    have : ev (phiS hφ) q = 0 := by
      show ((φ (Gf _ q.1) : ℝ) : ℂ) = 0
      rw [h0 (Gf _ q.1) hq]; simp
    rw [this, zero_mul]
  rw [act_mul _ (star X)]
  rcases hX with ((⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩) | ⟨y, rfl⟩
  · rw [Ahat0, star_one, act_one, act_one]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [raising_action hL, raising_star_action hL]
    exact (adjR (hT b) hε (hz π) (hf π) (hw π) (by omega) _).1
  · rw [Ahatv0, star_one, act_one, act_one]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [raising_variant_action hL, R0vs_act hL]
    exact (adjR (hT b) hε (hz π) (hf π) (hw π) (by omega) _).2
end Formalism.FourierDecayAlt.P.MAx2.R2
