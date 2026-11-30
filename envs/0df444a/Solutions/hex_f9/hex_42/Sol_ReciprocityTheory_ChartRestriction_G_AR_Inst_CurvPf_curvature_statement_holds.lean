-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf.curvature_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:11:02.569095+00:00
-- url     : https://prove2.me/submissions/ddd5b1a4-b189-4d1c-ad4e-c954ab30d7d0

import Definitions.hex_7d.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_CoefNonneg
import Definitions.hex_18.hex_6f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_CurvatureStatementHolds
import Theorems.hex_cc.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_cd_h
import Theorems.hex_1d.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_Yd_ne
import Theorems.hex_ea.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_coef_nonneg
import Theorems.hex_36.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_coef_pos
import Theorems.hex_88.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_leviV_re_line
import Theorems.hex_57.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_line_levi
import Theorems.hex_0b.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_tele
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_d8.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantNormalForms_exists_normal_frame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
open Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.L2DbarEstimates Filter Topology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
theorem _root_.solution : CurvGGStatement (E := E) := by
  intro r X la x0 z hz
  obtain ⟨b, hb, hgr⟩ := MajorantNormalForms.exists_normal_frame X hz
  have hgram : ∀ τ, gram τ.1 X.Gm (mat (rmul (cpt X x0 z) b) τ) =
      diagonal fun a : Fin r => ((sgn X.p0 (a : ℕ) : ℝ) : ℂ) := fun τ => (hgr τ).1
  have hval : ∀ ξ : Fin (nd X) → ℂ,
      (leviV (nd X) (fun w => ((-2 * Real.log (X.nfac la (cpt X x0 w)) : ℝ) : ℂ)) z ξ).re =
        ∑ τ, ∑ a : Fin r, ∑ j : Fin r, if (a : ℕ) < j then
          coef X la τ a j * ‖Yd X b z (WithLp.toLp 2 ξ) τ j a‖ ^ 2 else 0 := by
    intro ξ
    rw [leviV_re_line (fun w => -2 * Real.log (X.nfac la (cpt X x0 w))) z (cd_h X x0 z hz la) ξ,
      line_levi hb hgram la]
    exact Finset.sum_congr rfl fun τ _ => tele X b z _ la τ
  constructor
  · intro hdom ξ
    rw [hval]
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs with h
    · exact mul_nonneg (coef_nonneg X la hdom τ a j h) (sq_nonneg _)
    · exact le_rfl
  · intro hs ξ hξ
    rw [hval]
    have hu : (WithLp.toLp 2 ξ : V (nd X)) ≠ 0 := fun h => hξ (by simpa using congrArg WithLp.ofLp h)
    obtain ⟨τ, a, j, haj, hY⟩ := Yd_ne X b hb z _ hu
    have hnn : ∀ τ' (a' j' : Fin r), 0 ≤ (if (a' : ℕ) < j' then
        coef X la τ' a' j' * ‖Yd X b z (WithLp.toLp 2 ξ) τ' j' a'‖ ^ 2 else 0) := by
      intro τ' a' j'
      split_ifs with h
      · exact mul_nonneg (coef_pos X la hs τ' a' j' h).le (sq_nonneg _)
      · exact le_rfl
    refine Finset.sum_pos' (fun τ' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun j' _ => hnn τ' a' j')
      ⟨τ, Finset.mem_univ _, Finset.sum_pos' (fun a' _ => Finset.sum_nonneg fun j' _ => hnn τ a' j')
        ⟨a, Finset.mem_univ _, Finset.sum_pos' (fun j' _ => hnn τ a j') ⟨j, Finset.mem_univ _, ?_⟩⟩⟩
    rw [if_pos haj]
    exact mul_pos (coef_pos X la hs τ a j haj) (pow_pos (norm_pos_iff.2 hY) 2)
end ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
