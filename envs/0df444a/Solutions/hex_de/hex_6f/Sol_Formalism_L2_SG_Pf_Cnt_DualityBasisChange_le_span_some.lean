-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.le_span_some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:17.825674+00:00
-- url     : https://prove2.me/submissions/912a961b-9b9a-4125-bbcb-3495c22d2c05

import Mathlib
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Theorems.hex_b2.hex_06.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_phi_inv_mem
import Theorems.hex_72.hex_fe.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_q_gS_inv_mem
import Theorems.hex_66.hex_4e.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_frame_g_zero_inl
import Theorems.hex_f9.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_frame_g_zero_inr
import Theorems.hex_fb.hex_3c.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locFam_some_inr
import Theorems.hex_73.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_fvec_cast
import Theorems.hex_d7.hex_7e.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_hd_eq
import Theorems.hex_71.hex_28.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locFam_inl
import Theorems.hex_09.hex_fe.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_bc_f_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_62.hex_2f.Thm_Formalism_L2_SG_Pf_Cnt_R3_fvec_cast
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b2.hex_83.Thm_PI_CntNotIntW_algMap_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
set_option maxHeartbeats 1000000
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (hA : ∀ p, Agree δ M p) (L : LocSp D M) (p : PlF D) {T T' : D.host.E}
    (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') {g : Loc.SplitG (M p).L} (hs : (M p).split = some g) :
    NG L p F0 F' ⊔ NX δ L p F0 ⊔ NX δ L p F'.fl ≤ Submodule.span (M p).L.O (Set.range (locFam L δ p F0 F')) := by
  have hq0 : (g.q : (D.s.atP p).Fp) ≠ 0 := by
    intro h
    apply g.q_irr.ne_zero
    exact Subtype.ext h
  have hq : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hq0, map_one]
  have haq : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) ∈ (M p).L.O := by
    rw [(hA p).2.2.2.1]
    exact PI.CntNotIntW.algMap_mem_O D p _ g.q.2
  have hF0 : ∀ b, L.bc p (F0.fvec b) ∈ Submodule.span (M p).L.O (Set.range (locFam L δ p F0 F')) := by
    intro b
    obtain ⟨w, hw, e⟩ := bc_f_eq hA L p F0 F' b
    rw [e]
    exact Submodule.smul_mem _ (⟨w, hw⟩ : (M p).L.O) (Submodule.subset_span ⟨_, rfl⟩)
  refine sup_le (sup_le ?_ ?_) ?_
  · unfold NG
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact hF0 a
    · obtain ⟨w, hw, hw1⟩ := phi_inv_mem hA p b
      have e : L.bc p (F'.fl.fvec b) - L.bc p (F0.fvec b) = (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) * w) • locFam L δ p F0 F' (Sum.inr b) := by
        rw [locFam_some_inr L p F0 F' hs, frame_g_zero_inr, frame_g_zero_inl, ← smul_sub, smul_smul, smul_smul]
        have h2 : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) * w * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹) * frFac δ p b = 1 := by
          calc _ = (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹)) * (w * frFac δ p b) := by ring
            _ = 1 := by rw [hq, hw1, one_mul]
        rw [h2, one_smul]
      have hc : (D.s.atP p).ιE (((Lat.gS D : ℕ) : D.host.E))⁻¹ * (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) * w) ∈ (M p).L.O := by
        rw [← mul_assoc]
        exact mul_mem (q_gS_inv_mem hA p hs) hw
      rw [hd_eq, e, smul_smul]
      exact Submodule.smul_mem _ (⟨_, hc⟩ : (M p).L.O) (Submodule.subset_span ⟨_, rfl⟩)
  · unfold NX
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    beta_reduce
    rw [← fvec_cast, ← locFam_inl]
    exact Submodule.subset_span ⟨_, rfl⟩
  · unfold NX
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    beta_reduce
    have e : frFac δ p a.castSucc • L.bc p (F'.fl.e a) =
        algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) • locFam L δ p F0 F' (Sum.inr a.castSucc) + locFam L δ p F0 F' (Sum.inl a.castSucc) := by
      rw [locFam_some_inr L p F0 F' hs, smul_smul, hq, one_smul, frame_g_zero_inr, frame_g_zero_inl, locFam_inl, fvec_cast,
        fvec_cast, sub_add_cancel]
    rw [e]
    exact add_mem (Submodule.smul_mem _ (⟨_, haq⟩ : (M p).L.O) (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.subset_span ⟨_, rfl⟩)
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
