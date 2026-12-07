-- Prove2me | solution 1 for GlobalTheory.ThK.BotReal.exists_fixed_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:25.481694+00:00
-- url     : https://prove2.me/submissions/654b948b-f4de-40f0-80ed-9e6155fd6e8e

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_79.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzEqOfIntegralsEq
import Definitions.hex_08.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDoublingPeriodFirst
import Theorems.hex_60.hex_cd.Thm_GlobalTheory_ThK_BotReal_exists_fixed
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_b0.hex_03.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CompletedLStripBounds_CompletedLBoundedInStrips_even
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_b3.hex_ad.Thm_GlobalTheory_RealLift_Main_hasExp_div
import Theorems.hex_a1.hex_69.Thm_GlobalTheory_RealLift_Main_i_actslaws
import Theorems.hex_f2.hex_c3.Thm_GlobalTheory_RealLift_Main_i_derex
import Theorems.hex_e0.hex_e4.Thm_GlobalTheory_RealLift_Main_i_fockex
import Theorems.hex_3c.hex_ac.Thm_GlobalTheory_RealLift_Main_i_formex
import Theorems.hex_f7.hex_40.Thm_GlobalTheory_RealLift_Main_i_frameex
import Theorems.hex_d3.hex_14.Thm_GlobalTheory_RealLift_Main_i_liefirst
import Theorems.hex_b5.hex_e4.Thm_GlobalTheory_RealLift_Main_i_liescalar
import Theorems.hex_fd.hex_14.Thm_GlobalTheory_RealLift_Main_i_liesecond
import Theorems.hex_aa.hex_6a.Thm_GlobalTheory_RealLift_Main_i_parity
import Theorems.hex_a3.hex_1f.Thm_GlobalTheory_RealLift_Main_i_polrange
import Theorems.hex_8b.hex_aa.Thm_GlobalTheory_RealLift_Main_i_vacline
import Theorems.hex_23.hex_7a.Thm_GlobalTheory_RealLift_Main_incM_map_piInf
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.BotReal
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.RealLift.Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThK.BotReal
theorem _root_.solution (hP : GlobalTheory.FunPr.Hypotheses₂) (B : Base F E) {a a' : ℕ} (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (h : IsTriple B G X om om') :
    ∃ f ∈ G.M.Pol B.ψ B.emb, f ≠ 0 ∧ ∀ k ∈ KInf σ G.V B.emb, Acts (evI F) (om (k, 1)) f f := by
  have hpar := i_parity F E σ B a a' G X om om' h
  obtain ⟨hb, hg, hc, hw, hw'⟩ := h
  have hpa : G.p + G.q < a - G.p := by have := hg.eBig; omega
  have hqa : G.p + G.q < a' - G.q := by have := hg.aBig; omega
  have hF : ∀ w, HasForm (a - G.p) G.p (a + a' - (G.p + G.q)) (G.p + G.q) (((B.mα w - B.mβ w : ℤ) : ℚ) / 2) := fun w => by
    obtain ⟨m, hm⟩ := hg.even
    obtain ⟨k0, hk0⟩ := hpar w
    have hlt := hg.kappa w
    generalize hR : a + a' - (G.p + G.q) = R
    generalize hS : G.p + G.q = S at *
    have hk : (0 : ℤ) < k0 - m + S := by omega
    have hk' : (0 : ℤ) < k0 + m - S := by omega
    have ec : cPair R S = (m : ℚ) - S := by
      unfold cPair
      have : (R : ℚ) + S = m + m := by exact_mod_cast (by omega : R + S = m + m)
      linarith
    have ek : (((B.mα w - B.mβ w : ℤ) : ℚ) / 2) = k0 := by rw [hk0]; push_cast; ring
    exact i_formex _ _ R S _ (k0 - m + S).toNat (k0 + m - S).toNat (by omega) (by omega) (by omega) (by omega)
      (by rw [ec, ek]; rw [show (((k0 - m + S : ℤ).toNat : ℕ) : ℚ) = ((k0 - m + S : ℤ) : ℚ) by
            exact_mod_cast Int.toNat_of_nonneg hk.le]; push_cast; ring)
      (by rw [ec, ek]; rw [show (((k0 + m - S : ℤ).toNat : ℕ) : ℚ) = ((k0 + m - S : ℤ) : ℚ) by
            exact_mod_cast Int.toNat_of_nonneg hk'.le]; push_cast; ring)
  choose A hA hAθ using fun w => i_frameex _ _ _ _ _ (hg.hV.sig w) (hg.hV.cartan w)
  choose C hC hCθ using fun w => i_frameex _ _ _ _ _ (hg.hW.sig w) (hg.hW.cartan w)
  have hA1 : ∀ w, IsFrame ((1 : ℂ) • (incM F G.V.J).map (piInf (B.emb w))) (A w) := fun w => by
    rw [incM_map_piInf, one_smul]; exact hA w
  have hC1 : ∀ w, IsFrame (Complex.I • (incM F G.W.J).map (piInf (B.emb w))) (C w) := fun w => by
    rw [incM_map_piInf]; exact hC w
  have fr : Framed B.emb (incM F G.V.J) (incM F G.W.J) 1 Complex.I A C := ⟨one_mul _, hA1, hC1⟩
  have hvl := i_vacline i_derex
  have hfe := i_fockex i_derex
  have hfst := i_liefirst (i_liesecond hP i_derex hfe hvl (i_liescalar hP i_derex hvl))
  obtain ⟨Φ, hΦ⟩ := hfe F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co 1 Complex.I A C hb.cm hb.std fr
  have hr := i_polrange i_actslaws i_derex hvl F E σ _ _ _ _ _ _ G.V G.W G.M B.ψ B.emb A C Φ hb.cm hb.std fr hAθ hCθ hΦ
  have hwp : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F G.V.J) (incM F G.W.J) G.M.co X.β (X.β / X.α) om := hw
  obtain ⟨d, hd, hB1⟩ := hwp.2.1
  have hW1 := hfst F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co d 1 Complex.I A C Φ _ _ _ hb.cm hb.std fr hΦ hd hB1
    (hasExp_div B.emb hc.expβ hc.expα)
  have hadm := fun g => (hwp.isUSplitting).adm g
  have hx : ∀ w, (((((B.mα w - B.mβ w : ℤ) : ℚ) / 2 : ℚ) : ℂ) + (((B.mβ w - B.mα w : ℤ) : ℂ) / 2)) = 0 := fun w => by
    push_cast; ring
  exact exists_fixed B G.M om Φ hΦ.1 _ hF _ hx hr hb.cm A hA1 hAθ hW1 hadm
end GlobalTheory.ThK.BotReal
