-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_abelian__lamw_link_4c11bc7e66ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:27:26.195196+00:00
-- url     : https://prove2.me/submissions/579a12f6-dc25-4604-b9b7-1133a9d2bdd8

import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_2c.hex_62.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkNum
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_9f.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_CmFrameOfEq
import Theorems.hex_5a.hex_c6.Thm_P2M_Formalism_L2_Pj_abelian__cm_frame_of_eq_3cc08bd6d44f
import Theorems.hex_ad.hex_0c.Thm_P2M_Formalism_L2_Pj_abelian__LamLetters_lines_26966aa7cf41
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_8d.Thm_Formalism_L2_LamCM_lambda_lower_bound
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_c0.hex_8c.Thm_Formalism_L2_Pj_supE_cusp_ne_top
import Theorems.hex_fa.hex_cd.Thm_Formalism_L2_Pj_supN_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_93.hex_94.Thm_P2M_Formalism_L2_Pj_abelian__half_max_0fd5a8f9361d
import Theorems.hex_73.hex_0a.Thm_P2M_Formalism_L2_Pj_abelian__holSub_SS_208100f4f966
import Theorems.hex_bf.hex_da.Thm_P2M_Formalism_L2_Pj_abelian__mean_restrict_aef3515ff86b
import Theorems.hex_47.hex_55.Thm_P2M_Formalism_L2_Pj_abelian__pnorm_le_supN_1b2b25c632e1
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.abelian₂
open CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {D : D7}
namespace Formalism.L2.Pj.abelian₂
theorem _root_.solution (T : Formalism.L2.Pj.Core D) (h : LawsCore T) (large₂ : SizeData₂ D) (j : ℕ) (hj : InR D j)
    (w : WeightFamilies.Wt D j) (C A : ℝ) (hM5 : SiegelSpaceAlgebra (E := D.host.E)) (hKey : KeyCore)
    (hLH : ReciprocityTheory.MultiplicativeHeights.LemmaHStatement)
    (Xx : (T.U j T.σ₀).Comp → DataX D.host.E D.R.r) (hX : ∀ k, (Xx k).toData = (T.U j T.σ₀).X k)
    (M wf : ℝ) (hM : 0 < M)
    (hwf : ∀ k, (∑ τ, ((T.U j T.σ₀).X k).spread (laU (T.U j T.σ₀) (wtA w) w.n k) τ) ≤ wf) (hwf1 : 1 ≤ wf)
    (hr : 0 < D.R.r)
    (htr : ∀ k, ∀ v ∈ (Xx k).L', herm ((T.U j T.σ₀).X k).Gm v v = 0 → ∀ b : D.host.E, cc b = b → IsIntegral ℤ b →
      ∃ γ ∈ ((T.U j T.σ₀).X k).Γ, ((T.U j T.σ₀).X k).χ (laU (T.U j T.σ₀) (wtA w) w.n k) γ = 1 ∧
        ∀ τ : ((T.U j T.σ₀).X k).Ψ, (γ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E).map τ.1 =
          ((T.U j T.σ₀).X k).flowMat v τ ((M : ℂ) * τ.1 b))
    (hAA : ∀ k, ∀ a ∈ D.host.AA, ∀ v ∈ (Xx k).L', a • v ∈ (Xx k).Λ)
    (aMax : ℕ) (hPt : ∀ La, LamPtSt T j La) (hDeg : LamDegSt T.Q.H large₂.logOm) (hInd : LamIndSt)
    (hTie : ∀ k, LamTieSt T h j w (laOf Xx M wf k) aMax) (hLa1 : ∀ k, 1 ≤ laOf Xx M wf k)
    (hroom : ∀ k, ∀ s : ℕ, s ≤ aMax →
      (pDeg large₂.logOm + (1 / 2) * Real.log (laOf Xx M wf k)) *
          ((s : ℝ) + ((D.R.f * ((T.Q.Dw j).p + (T.Q.Dw j).q) : ℕ) : ℝ) * w.n) +
        (s : ℝ) * Real.log ((D.R.r : ℝ) * laOf Xx M wf k) ≤
      WeightFamilies.PP0v D large₂ C A * (1 + Real.log w.size) * w.size) :
    Formalism.MainNotions.Gaps.EtaleWeightGaps.LAMwAt large₂ (recB h) j w C A := by
  classical
  letI := T.Q.H.starRing
  intro F hF hF0
  have hFC : F.1 ∈ T.C j w := cutR_le T.C j w F.2
  have hhol : rdU (T.U j T.σ₀) F.1 ∈ holSub (T.U j T.σ₀).X (laU (T.U j T.σ₀) (wtA w) w.n) :=
    ((mem_cusp _ _ _ _ _ F.1).1 hFC).2 T.σ₀ T.good_σ₀
  have hSS := holSub_SS hM5 (T.U j T.σ₀).X (laU (T.U j T.σ₀) (wtA w) w.n) hhol
  have hfin : supE (T.U j T.σ₀).X (laU (T.U j T.σ₀) (wtA w) w.n) (rdU (T.U j T.σ₀) F.1) ≠ ⊤ :=
    supE_cusp_ne_top T.good_σ₀ hFC
  have hF1 : F.1 ≠ 0 := fun h0 => hF0 (Subtype.ext h0)
  have hpos : 0 < supN (T.U j T.σ₀).X (laU (T.U j T.σ₀) (wtA w) w.n) (rdU (T.U j T.σ₀) F.1) := by
    rcases (ENNReal.toReal_nonneg : 0 ≤ (supE (T.U j T.σ₀).X (laU (T.U j T.σ₀) (wtA w) w.n)
      (rdU (T.U j T.σ₀) F.1)).toReal).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (h.supDef j hj (wtA w) w.n (dom_wtA w) T.σ₀ T.good_σ₀ F.1 hFC heq.symm) hF1
  obtain ⟨k, z0, hz0, hlt⟩ := half_max (T.U j T.σ₀).X (laU (T.U j T.σ₀) (wtA w) w.n) (rdU (T.U j T.σ₀) F.1) hpos hfin
  have hhalf : ∀ x ∈ ((T.U j T.σ₀).X k).dom, ((T.U j T.σ₀).X k).pnorm (laU (T.U j T.σ₀) (wtA w) w.n k)
      (rdU (T.U j T.σ₀) F.1 k) x ≤
      2 * ((T.U j T.σ₀).X k).pnorm (laU (T.U j T.σ₀) (wtA w) w.n k) (rdU (T.U j T.σ₀) F.1 k) z0 :=
    fun x hx => (pnorm_le_supN _ _ _ hfin k x hx).trans hlt.le
  have hposz : 0 < ((T.U j T.σ₀).X k).pnorm (laU (T.U j T.σ₀) (wtA w) w.n k) (rdU (T.U j T.σ₀) F.1 k) z0 := by
    linarith
  obtain ⟨x, lam, hx, hLB, hPx⟩ := cm_frame_of_eq (Xx k) ((T.U j T.σ₀).X k) (hX k) _ _ z0 M wf (hSS k) hM
    (hwf k) hwf1 hr (htr k) hz0 hhalf hposz
  obtain ⟨o, L, σ₁, y, eY, hcl⟩ := hPt (laOf Xx M wf k) h hj k ⟨x, hx⟩ (Xx k) (hX k) (hAA k) lam hLB
  obtain ⟨a, G, hG0, hsa, hloc, harch⟩ := hTie k k ⟨x, hx⟩ o L σ₁ y eY hcl F hF hF0 hPx
  obtain ⟨hGood, hL, hmr, -, -, -, -, -⟩ := hcl
  have hdeg := hDeg T.Q.l T.Q.c (fun _ => rfl) _ _ D.R.f o (laOf Xx M wf k) hGood
  have hdet := hInd D.host.E T.Q.H T.Q.l T.Q.c (fun _ => rfl) _ _ D.R.f o (laOf Xx M wf k) hGood L hL
  obtain ⟨hlg, hnd⟩ := L.lines hGood hL hdeg
  have hGood' := hGood
  obtain ⟨-, -, -, -, -, -, -, -, hgB, -, -, -, -, -, -, -, -, -, hTg, hLg, hkl, hka, -⟩ := hGood'
  have hSpos : ∀ σ : o.K₁ →+* ℂ, 0 < (recB h).supN j w (σ.comp (algebraMap T.Q.c.F o.K₁)) F := by
    intro σ
    rcases ((recB h).supN_nonneg j w (σ.comp (algebraMap T.Q.c.F o.K₁)) F).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (((recB h).supN_eq_zero j w _ F).1 heq.symm) hF0
  have h5 := lambda_lower_bound hKey hLH o.K₁ o.xB o.Tl o.LamL (D.host.E →+* ℂ) L.m L.e L.ℓ L.U G a w.n D.R.r
    (laOf Xx M wf k) large₂.logOm (fun σ => (recB h).supN j w (σ.comp (algebraMap T.Q.c.F o.K₁)) F) hTg hLg hkl hka
    hlg hnd hdet hG0 (hLa1 k) (by exact_mod_cast hr) hmr hSpos hloc harch
  beta_reduce at h5
  have h2 := mean_restrict (K := T.Q.c.F) (L := o.K₁) (fun τ => Real.log ((recB h).supN j w τ F))
  beta_reduce at h2
  rw [h2] at h5
  have h3 : WeightFamilies.meanLogSup (recB h) F = (∑ τ : T.Q.c.F →+* ℂ, Real.log ((recB h).supN j w τ F)) /
      (Module.finrank ℚ T.Q.c.F : ℝ) := by
    rw [WeightFamilies.meanLogSup, NumberField.Embeddings.card T.Q.c.F ℂ]
  rw [h3]
  have hgR : (o.xB.P.g : ℝ) = ((D.R.f * ((T.Q.Dw j).p + (T.Q.Dw j).q) : ℕ) : ℝ) := by rw [hgB]
  have hr' := hroom k _ hsa
  rw [hgR] at h5
  linarith
end Formalism.L2.Pj.abelian₂
