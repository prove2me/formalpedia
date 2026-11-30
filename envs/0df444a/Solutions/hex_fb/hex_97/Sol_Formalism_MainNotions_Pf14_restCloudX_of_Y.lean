-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.restCloudX_of_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:56.530394+00:00
-- url     : https://prove2.me/submissions/f7abc840-b11c-44b0-a777-8306398505a4

import Definitions.hex_66.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_OrdMaxRest
import Definitions.hex_9c.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RestCloudXOfY
import Theorems.hex_7c.hex_7e.Thm_Formalism_MainNotions_Pf14_Re_le_scale_HL
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic
import Theorems.hex_b9.hex_cd.Thm_Formalism_MainNotions_Pf14_ordMax_rest
import Theorems.hex_c9.hex_08.Thm_Formalism_MainNotions_Pf14_restW_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (hY : RestCloudY D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) :
    RestCloudX D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 := by
  intro hA h14a h14b
  obtain ⟨Ct0, CD1, C₁, h0, h1, h2, hS⟩ := hY hA h14a h14b
  refine ⟨Ct0, CD1, max C₁ 1, h0, h1, lt_of_lt_of_le h2 (le_max_left _ _), ?_⟩
  intro C hC p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H φ hφ K
    _ _ hk hrk F hF E' hE' nb B hB hli hc e he htgt hm g hhm hg hbasis FsB hFsB
  obtain ⟨Θ, hΘ, n2, tT, D1, sh, a2, a3, a4, a5, a6⟩ :=
    hS C (le_trans (le_max_left _ _) hC) p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H
      φ hφ K hk hrk F hF E' hE' nb B hB hli hc e he htgt hm g hhm hg hbasis FsB hFsB
  have hBs := hyps_basic (C := C) (le_trans (le_max_right _ _) hC) H
  have hW : tableLineDegreeFive.WeightHyp TT aT bT cpp c0 a lam0 := H.2.2.2.2.1
  have hm2 : 2 ≤ m := by have := hBs.m_ge; omega
  refine ⟨Θ, hΘ, n2, r * TT.card * c0 + 2 * r * n' * cpp, tT, D1, sh, ?_, a2, a3, fun i => ⟨a4 i, ?_⟩, a5, a6⟩
  · unfold om
    push_cast
    exact le_refl _
  · exact Re_le_scale_HL hSet.1 m r (restW TT lam0) (restW_dom (by omega) TT lam0 hW.2.1) e he _
      (ordMax_rest hm2 hW r) (a4 i)
end Formalism.MainNotions.Pf14
