-- Prove2me | solution 1 for Formalism.L2.Col.clPf_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:49:34.481243+00:00
-- url     : https://prove2.me/submissions/74a3d66b-a9c3-493e-8733-b993aca597c3

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_f2.hex_a1.Thm_Formalism_L2_Col_clPf_mul_assoc
import Theorems.hex_1c.hex_c8.Thm_Formalism_L2_Col_clPf_red_comp
import Theorems.hex_74.hex_42.Thm_Formalism_L2_Col_clPf_pat_cast
import Theorems.hex_48.hex_06.Thm_Formalism_L2_Col_clPf_mul_cast
import Theorems.hex_99.hex_15.Thm_Formalism_L2_Col_clPf_top_cast
import Theorems.hex_fe.hex_bf.Thm_Formalism_L2_Col_clPf_pat_congr
import Theorems.hex_4c.hex_3b.Thm_Formalism_L2_Col_clPf_lam_congr
import Theorems.hex_d2.hex_56.Thm_Formalism_L2_Col_clPf_top_congr
import Theorems.hex_e2.hex_e8.Thm_Formalism_L2_Col_clPf_unitV
import Theorems.hex_bc.hex_4a.Thm_Formalism_L2_Col_clPf_cond_iff
import Theorems.hex_4e.hex_11.Thm_Formalism_L2_Col_clPf_phiGS_val
import Theorems.hex_8b.hex_a9.Thm_Formalism_L2_Col_clPf_lamGBS
import Theorems.hex_c9.hex_ed.Thm_Formalism_L2_Col_clPf_det_red
import Theorems.hex_dc.hex_d5.Thm_Formalism_L2_Col_clPf_det_unit
import Theorems.hex_36.hex_d4.Thm_Formalism_L2_Col_clPf_pat_JGsym
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_58.hex_2f.Thm_Formalism_L2_Col_clPf_core
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]
namespace Formalism.L2.Col
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {q k₀ rS r t j c' n' c n : ℕ} (h : PhiGSLawHyp P q k₀ rS r t j c' n' c n)
    (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    {γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hγ : γ ∈ LocE.JGsym P q k₀ rS r t n c)
    {κ : Sp E (n' + c') ≃ₗ[E] Sp E (n' + c')} (hκ : κ ∈ LocE.JGsym P q k₀ rS r t n' c') (x : HomE E (n' + c') (n + c))
    (hC : symPhiCond P q k₀ rS r t j c n (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x)) :
    symPhiCond P q k₀ rS r t j c n (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap)) ∧
      LocE.PhiGS q ψ₀ χ k₀ rS r t j c' n' c n (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap) =
        LocE.lamGBS q ψ₀ χ k₀ r t j n c γ.toLinearMap * (LocE.unitV (χ (j - 1)) ((LinearEquiv.det γ : Eˣ) : E))⁻¹ *
          (LocE.lamGBS q ψ₀ χ k₀ r t (j - 1) n' c' κ.toLinearMap * (LocE.unitV (χ (j - 1)) ((LinearEquiv.det κ : Eˣ) : E))⁻¹) *
            LocE.PhiGS q ψ₀ χ k₀ rS r t j c' n' c n x := by
  obtain ⟨hq, hu, hj, hk', hk, hr, ht, hsrc, htgt⟩ := h
  have hq0 := ciQ_ne_zero hu
  have hBt : n + c = r + (j - 1) * t + t := by
    rw [htgt]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have hra : r ≤ r + (j - 1) * t := Nat.le_add_right _ _
  have hkr : k₀ < r := by omega
  have hrN : r ≤ n + c := by omega
  have hrN' : r ≤ n' + c' := by omega
  obtain ⟨hXI, hXP⟩ := (clPf_cond_iff hq hu hr (by omega) _).1 hC
  have hGP : clPfPat k₀ rS r t (r + (j - 1) * t + t) (r + (j - 1) * t + t) (clPfRed P q k₀ c n c n γ.toLinearMap) :=
    clPf_pat_cast hBt hBt (clPf_pat_JGsym hq hu hk hr hrN hγ)
  have hKP : clPfPat k₀ rS r t (r + (j - 1) * t) (r + (j - 1) * t) (clPfRed P q k₀ c' n' c' n' κ.toLinearMap) :=
    clPf_pat_cast hsrc hsrc (clPf_pat_JGsym hq hu hk' hr hrN' hκ)
  have hXP' : clPfPat k₀ rS r t (r + (j - 1) * t + t) (r + (j - 1) * t) (clPfRed P q k₀ c' n' c n x) := clPf_pat_cast hBt rfl hXP
  have hGu : IsUnit (clPfTop (r + (j - 1) * t + t) (clPfRed P q k₀ c n c n γ.toLinearMap)).det := by
    rw [← clPf_top_cast _ hBt]
    exact clPf_det_unit hq0 hk hγ.1
  obtain ⟨hpat, hval⟩ := clPf_core (k₀ := k₀) (rS := rS) hr ht (A := r + (j - 1) * t) (J := j - 1) rfl ψ₀ χ hGP hXP' hKP hGu
  have hx : ∀ p p', p < n + c → p' < n' + c' → IntAt P (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x p p') :=
    fun p p' hp hp' => hXI p p' hp (by omega)
  have hR : ∀ p p', p < n + c → p' < r + (j - 1) * t →
      IntAt P (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap) p p') ∧
        clPfRed P q k₀ c' n' c n (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap) p p' =
          clPfMul (r + (j - 1) * t) (clPfMul (r + (j - 1) * t + t) (clPfRed P q k₀ c n c n γ.toLinearMap) (clPfRed P q k₀ c' n' c n x))
            (clPfRed P q k₀ c' n' c' n' κ.toLinearMap) p p' := by
    intro p p' hp hp'
    obtain ⟨h1, h2⟩ := clPf_red_comp (p := p) (p' := p') hq0 hk hk' hγ.1 hκ.1 hx hp (by omega)
    refine ⟨h1, ?_⟩
    rw [h2, clPf_mul_assoc, clPf_mul_cast hBt, clPf_mul_cast hsrc]
  have hC' : symPhiCond P q k₀ rS r t j c n
      (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap)) := by
    refine (clPf_cond_iff hq hu hr (by omega) _).2 ⟨fun p p' hp hp' => (hR p p' hp hp').1, ?_⟩
    refine clPf_pat_congr hra (by omega) (fun p p' hp hp' => ((hR p p' hp hp').2).symm) ?_
    exact clPf_pat_cast hBt.symm rfl hpat
  refine ⟨hC', ?_⟩
  have hanc : r + (j - 1) * t ≤ n + c := by omega
  rw [clPf_phiGS_val ψ₀ χ hkr hanc _ hC', clPf_phiGS_val ψ₀ χ hkr hanc _ hC,
    clPf_lamGBS hq0 ψ₀ χ (J := j) hk hkr (by omega) hγ.1, clPf_lamGBS hq0 ψ₀ χ (J := j - 1) hk' hkr (by omega) hκ.1,
    clPf_unitV, clPf_unitV, clPf_det_red hq0 hk hγ.1, clPf_det_red hq0 hk' hκ.1,
    clPf_top_cast (clPfRed P q k₀ c n c n γ.toLinearMap) hBt, clPf_top_cast (clPfRed P q k₀ c' n' c' n' κ.toLinearMap) hsrc]
  have e1 : clPfLam ψ₀ χ k₀ r t (j - 1) (clPfRed P q k₀ c' n' c n (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap)) =
      clPfLam ψ₀ χ k₀ r t (j - 1) (clPfMul (r + (j - 1) * t) (clPfMul (r + (j - 1) * t + t) (clPfRed P q k₀ c n c n γ.toLinearMap)
        (clPfRed P q k₀ c' n' c n x)) (clPfRed P q k₀ c' n' c' n' κ.toLinearMap)) :=
    clPf_lam_congr ψ₀ χ (by omega) (le_refl _) fun p p' hp hp' => (hR p p' (by omega) hp').2
  have e2 : clPfTop (r + (j - 1) * t) (clPfRed P q k₀ c' n' c n (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap)) =
      clPfTop (r + (j - 1) * t) (clPfMul (r + (j - 1) * t) (clPfMul (r + (j - 1) * t + t) (clPfRed P q k₀ c n c n γ.toLinearMap)
        (clPfRed P q k₀ c' n' c n x)) (clPfRed P q k₀ c' n' c' n' κ.toLinearMap)) :=
    clPf_top_congr fun p p' hp hp' => (hR p p' (by omega) hp').2
  rw [Nat.sub_add_cancel hj] at hval
  rw [e1, e2]
  exact hval
end Formalism.L2.Col
