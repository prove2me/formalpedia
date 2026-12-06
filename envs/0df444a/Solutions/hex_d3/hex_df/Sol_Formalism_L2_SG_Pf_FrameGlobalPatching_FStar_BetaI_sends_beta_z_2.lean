-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI.sends_beta_z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:26:32.680681+00:00
-- url     : https://prove2.me/submissions/facbc398-29a1-4e24-85dd-06807bc80bb8

import Mathlib
import Definitions.hex_53.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SendsB
import Definitions.hex_36.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartialIsometryExtension
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Definitions.hex_ee.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarMinors
import Definitions.hex_34.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DetZhatSwapUnit
import Definitions.hex_55.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIE
import Theorems.hex_68.hex_eb.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_X_f__f2ab20c22d14
import Theorems.hex_bc.hex_53.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_z_orthG
import Theorems.hex_82.hex_80.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_X_le_orthG
import Theorems.hex_ab.hex_7e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_starLast_sub_mem
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_1d.hex_30.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_perp_f__a12f9b66b97d
import Theorems.hex_8f.hex_b0.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_locF__last_5385ee80d513
import Theorems.hex_ac.hex_99.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_sF__last_51bffadc03f0
import Theorems.hex_84.hex_10.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_tf__fc14f01bd738
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdCut BwdBetaCut BwdNP BetaI
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
variable (p : PlF D) (γ : TermDef.Term D u u' F0 what₂) (F'₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
  (ψ : (locH Zd p).Wb (tLoc Zd p γ).f' ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb (locF' Zd p F'₂))
  (β₀ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
theorem _root_.solution
    (hS : (locH Zd p).SendsTo ψ.toLinearMap 1 1 ((tLoc Zd p γ).f' (Fin.last D.R.rS)) (locF' Zd p F'₂ (Fin.last D.R.rS)))
    (hzβ : β₀ (repF γ).fl.z = F'₂.fl.z) : SendsB Zd p γ F'₂ ψ β₀ (repF γ).fl.z := by
  intro hm hm₂
  obtain ⟨g, hg⟩ : ∃ g, g = frameAct (frame (repF γ)) (admXi D γ.lam (lf D F0) (repF γ))⁻¹ (Fin.last D.R.rS) :=
    ⟨_, rfl⟩
  have hd : g - (repF γ).fl.z ∈ Xsp (repF γ) := hg ▸ starLast_sub_mem γ
  have hlast : (tLoc Zd p γ).f' (Fin.last D.R.rS) = baseChange₂ D p g := by
    rw [tf', hg]
    have h1 : TermLoc.sgnP' D p (Fin.last D.R.rS) * frFac Zd.δ p (Fin.last D.R.rS) = 1 := sF'_last Zd p
    rw [h1, one_smul]
  have hgo : g ∈ orth (VS D) (Xsp (repF γ)) := by
    have e : g = (repF γ).fl.z + (g - (repF γ).fl.z) := by abel
    rw [e]
    exact add_mem (z_orthG (repF γ)) (X_le_orthG (repF γ) hd)
  have hmem : (tLoc Zd p γ).f' (Fin.last D.R.rS) ∈ (locH Zd p).perp ((locH Zd p).X (tLoc Zd p γ).f') :=
    hlast ▸ bcP_perp_f' Zd p γ hgo
  have h2 : baseChange₂ D p (β₀ (repF γ).fl.z) = locF' Zd p F'₂ (Fin.last D.R.rS) := by
    rw [hzβ, locF'_last]
  have h3 : (1 : (D.s.atP p).Ep) • ψ.toLinearMap ((locH Zd p).mkW (tLoc Zd p γ).f' ⟨_, hmem⟩) =
      (1 : (D.s.atP p).Ep) • (locH Zd p).mkW (locF' Zd p F'₂) ⟨_, hm₂⟩ :=
    hS ⟨(tLoc Zd p γ).f' (Fin.last D.R.rS), hmem⟩ ⟨baseChange₂ D p (β₀ (repF γ).fl.z), hm₂⟩ rfl h2
  have h3' := ((one_smul _ _).symm.trans h3).trans (one_smul _ _)
  have hX : baseChange₂ D p (repF γ).fl.z - (tLoc Zd p γ).f' (Fin.last D.R.rS) ∈ (locH Zd p).X (tLoc Zd p γ).f' := by
    rw [hlast, ← (baseChange₂ D p).map_sub]
    have : (repF γ).fl.z - g = -(g - (repF γ).fl.z) := by abel
    rw [this]
    exact bcP_X_f' Zd p γ ((Xsp (repF γ)).neg_mem hd)
  have h4 : (locH Zd p).mkW (tLoc Zd p γ).f' ⟨baseChange₂ D p (repF γ).fl.z, hm⟩ =
      (locH Zd p).mkW (tLoc Zd p γ).f' ⟨_, hmem⟩ := (Submodule.Quotient.eq _).2 hX
  exact (congrArg ψ h4).trans h3'
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
