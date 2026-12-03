-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.uw_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:01:27.8399+00:00
-- url     : https://prove2.me/submissions/4edd029f-2519-44d5-bed2-a8d35d369188

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_4b.hex_ab.Thm_Formalism_FourierDecayAlt_P_PBM_mulVec_bvec_apply
import Theorems.hex_a2.hex_73.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_herm_bvec_esI__4a59eeeb9619
import Theorems.hex_73.hex_97.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_herm_bvec_eI__f8843b1b11ed
import Theorems.hex_40.hex_16.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_UH
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (o ρ : ℕ) (z : Fin (2 * ρ + k + 1) → ℂ) (G : B.Mat k (o + ρ))
    (hG : G ∈ UWset k (o + ρ) (liftVec k o ρ z)) : ιLev k o ρ (midB o ρ G) = G := by
  have hfix : ∀ q : Fin (2 * (o + ρ) + k + 1), ¬ (o ≤ q.val ∧ q.val < 2 * ρ + k + 1 + o) → G *ᵥ bvec q = bvec q := by
    intro q hq
    by_cases h1 : q.val < o
    · have e : q = eI k (o + ρ) ⟨q.val, by omega⟩ := by ext; simp [eI]
      rw [e]; exact (hG.2.1 _).1
    · have e : q = esI k (o + ρ) ⟨2 * (o + ρ) + k - q.val, by omega⟩ := by ext; simp [esI]; omega
      rw [e]; exact (hG.2.1 _).2
  ext p q
  by_cases hq : o ≤ q.val ∧ q.val < 2 * ρ + k + 1 + o
  · by_cases hp : o ≤ p.val ∧ p.val < 2 * ρ + k + 1 + o
    · have ep : p = levPos k o ρ ⟨p.val - o, by omega⟩ := by ext; simp [levPos]; omega
      have eq : q = levPos k o ρ ⟨q.val - o, by omega⟩ := by ext; simp [levPos]; omega
      rw [ep, eq, lev_levPos]; rfl
    · rw [lev_out_row o ρ _ p q hp, if_neg (by intro h; rw [h] at hp; exact hp hq)]
      rw [show G p q = (G *ᵥ bvec q) p from (mulVec_bvec_apply G q p).symm]
      have hqne : ∀ c : Fin (2 * (o + ρ) + k + 1), ¬ (o ≤ c.val ∧ c.val < 2 * ρ + k + 1 + o) → bvec q c = 0 := by
        intro c hc
        simp only [bvec, Pi.single_apply]
        rw [if_neg]; intro h; rw [h] at hc; exact hc hq
      by_cases h1 : p.val < o
      · have e : p = eI k (o + ρ) ⟨p.val, by omega⟩ := by ext; simp [eI]
        rw [e, ← herm_bvec_esI' (G *ᵥ bvec q), ← (hG.2.1 _).2, TwoByOneBlock.herm_UH hG.1, herm_bvec_esI']
        refine (hqne _ ?_).symm
        simp [eI]; omega
      · have e : p = esI k (o + ρ) ⟨2 * (o + ρ) + k - p.val, by omega⟩ := by ext; simp [esI]; omega
        rw [e, ← herm_bvec_eI' (G *ᵥ bvec q), ← (hG.2.1 _).1, TwoByOneBlock.herm_UH hG.1, herm_bvec_eI']
        refine (hqne _ ?_).symm
        simp [esI]; omega
  · rw [lev_out_col o ρ _ p q hq, show G p q = (G *ᵥ bvec q) p from (mulVec_bvec_apply G q p).symm, hfix q hq]
    simp [bvec, Pi.single_apply]
end Formalism.FourierDecayAlt.P.PBM
