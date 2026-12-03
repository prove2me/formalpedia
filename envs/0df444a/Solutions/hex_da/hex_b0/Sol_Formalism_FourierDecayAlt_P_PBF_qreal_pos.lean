-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.qreal_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:49:10.827228+00:00
-- url     : https://prove2.me/submissions/fb20606f-6491-48c4-8fa6-d4bfe754ef65

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_f8.hex_c9.Thm_Formalism_FourierDecayAlt_P_PBF_sign_facts
import Theorems.hex_7a.hex_8b.Thm_Formalism_FourierDecayAlt_P_JCTx5_gap4
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (hOK : P.OK) (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (y : ℝ) (hy : I.OnCut P.u P.u' l y) :
    0 < -(P.T * P.T') * ∏ i ∈ Icc 1 P.k, ((y + 1 / 2 + P.u i) * (y + 1 / 2 + P.u' i)) := by
  have hs : (y + 1 / 2 + P.u l) * (y + 1 / 2 + P.u' l) < 0 ∧
      ∀ i, 1 ≤ i → i ≤ P.k → i ≠ l → 0 < (y + 1 / 2 + P.u i) * (y + 1 / 2 + P.u' i) := by
    rcases hy with hy | hy
    · exact sign_facts P.u P.u' P.k l hl1 hlk (Formalism.FourierDecayAlt.P.JCTx5.gap4 P hOK) y hy
    · obtain ⟨h1, h2⟩ := sign_facts P.u' P.u P.k l hl1 hlk
        (fun i h1 h2 => let g := Formalism.FourierDecayAlt.P.JCTx5.gap4 P hOK i h1 h2; ⟨g.2.1, g.1, g.2.2.2, g.2.2.1⟩) y hy
      refine ⟨by linarith [mul_comm (y + 1 / 2 + P.u l) (y + 1 / 2 + P.u' l)], fun i a b c => ?_⟩
      have := h2 i a b c
      linarith [mul_comm (y + 1 / 2 + P.u i) (y + 1 / 2 + P.u' i)]
  have hl : l ∈ Icc 1 P.k := Finset.mem_Icc.2 ⟨hl1, hlk⟩
  rw [← Finset.mul_prod_erase _ _ hl]
  have hrest : 0 < ∏ i ∈ (Icc 1 P.k).erase l, ((y + 1 / 2 + P.u i) * (y + 1 / 2 + P.u' i)) := by
    apply Finset.prod_pos
    intro i hi
    obtain ⟨hil, hi⟩ := Finset.mem_erase.1 hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    exact hs.2 i hi1 hi2 hil
  have hT : 0 < P.T * P.T' := mul_pos hOK.T_pos hOK.T'_pos
  have := mul_neg_of_neg_of_pos hs.1 hrest
  nlinarith
end Formalism.FourierDecayAlt.P.PBF
