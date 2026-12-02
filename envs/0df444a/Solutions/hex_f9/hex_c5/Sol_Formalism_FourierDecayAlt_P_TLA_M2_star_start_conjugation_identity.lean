-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.star_start_conjugation_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:17:42.957282+00:00
-- url     : https://prove2.me/submissions/b2f85038-cb05-4e2c-adb4-749d8367f695

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_84.hex_e3.Thm_Formalism_FourierDecayAlt_P_TLA_M2_zfns_fns
import Theorems.hex_ae.hex_e4.Thm_Formalism_FourierDecayAlt_P_TLA_M2_star_comm_zfns
import Theorems.hex_b6.hex_b9.Thm_Formalism_FourierDecayAlt_P_TLA_M2_nabs_wt
import Theorems.hex_2f.hex_63.Thm_Formalism_FourierDecayAlt_P_TLA_M2_wti_wt
import Theorems.hex_f7.hex_e7.Thm_Formalism_FourierDecayAlt_P_TLA_M2_weight_inverse_identity
import Theorems.hex_bd.hex_01.Thm_Formalism_FourierDecayAlt_P_Fr8_wti_wt
import Theorems.hex_96.hex_df.Thm_Formalism_FourierDecayAlt_P_Fr9_wti_wt
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution (L : LevelData A r) (st : Start A) (hL : IsStarLevel L) (h : IsLevelStart L st) (Y : ℂ) :
    L.GG * L.ζi * L.ζbi * star (L.l0 Y + L.ζb * L.ζi * L.GGi * st.ee Y) * (L.ζ * L.ζb * L.GGi) =
      star (L.l0 Y + L.ζb * L.ζi * L.GGi * st.ee Y) - L.TT • (L.ζbi * L.GGi) := by
  have hL' := hL
  unfold IsStarLevel at hL'
  obtain ⟨-, hnab, -⟩ := hL'
  have mz : ∀ {g : A}, g ∈ zfns L → ∀ x ∈ ({L.ζ, L.ζi, L.ζb, L.ζbi, L.GG, L.GGi} : Set A), Commute x g := by
    intro g hg x hx
    exact L.fns_comm x (Set.mem_union_right _ hx) g (zfns_fns L hg)
  obtain ⟨Q, hQdef⟩ : ∃ Q : A, Q = -(algebraMap ℂ A (Y + 1 / 2) * (L.ζb * L.GGi)) + L.ζb * L.ζi * L.GGi * st.ee Y :=
    ⟨_, rfl⟩
  have hQ : ∀ g ∈ zfns L, Commute Q g := by
    intro g hg
    rw [hQdef]
    refine Commute.add_left (Commute.neg_left ?_) ?_
    · exact (Algebra.commute_algebraMap_left _ _).mul_left ((mz hg _ (by simp)).mul_left (mz hg _ (by simp)))
    · exact (((mz hg _ (by simp)).mul_left (mz hg _ (by simp))).mul_left (mz hg _ (by simp))).mul_left
        (h.ee_fn Y g hg)
  have hsQ := star_comm_zfns L hL hQ
  have hcw : Commute (star Q) (L.ζ * L.ζb * L.GGi) :=
    ((hsQ _ (by unfold zfns; simp)).mul_right (hsQ _ (by unfold zfns; simp))).mul_right (hsQ _ (by unfold zfns; simp))
  have e : L.l0 Y + L.ζb * L.ζi * L.GGi * st.ee Y = -L.nab + Q := by
    rw [hQdef]
    unfold LevelData.l0
    abel
  rw [e, star_add, star_neg, hnab]
  calc L.GG * L.ζi * L.ζbi * (-L.nabs + star Q) * (L.ζ * L.ζb * L.GGi)
      = -(L.GG * L.ζi * L.ζbi * (L.nabs * (L.ζ * L.ζb * L.GGi))) +
          L.GG * L.ζi * L.ζbi * (star Q * (L.ζ * L.ζb * L.GGi)) := by noncomm_ring
    _ = -(L.GG * L.ζi * L.ζbi * (L.ζ * L.ζb * L.GGi * L.nabs + L.TT • (L.ζ * L.GGi * L.GGi))) +
          L.GG * L.ζi * L.ζbi * (L.ζ * L.ζb * L.GGi * star Q) := by rw [nabs_wt L, hcw.eq]
    _ = -(L.GG * L.ζi * L.ζbi * (L.ζ * L.ζb * L.GGi) * L.nabs +
            L.TT • (L.GG * L.ζi * L.ζbi * (L.ζ * L.GGi * L.GGi))) +
          L.GG * L.ζi * L.ζbi * (L.ζ * L.ζb * L.GGi) * star Q := by
          rw [mul_add, mul_smul_comm]; simp only [mul_assoc]
    _ = -L.nabs + star Q - L.TT • (L.ζbi * L.GGi) := by
          rw [wti_wt L, weight_inverse_identity L]; simp only [one_mul]; abel
end Formalism.FourierDecayAlt.P.TLA.M2
