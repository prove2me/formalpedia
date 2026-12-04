-- Prove2me | solution 1 for Formalism.L2.Col.clPf_phiGSLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:14:40.830484+00:00
-- url     : https://prove2.me/submissions/78b44a40-45e7-4bf1-9655-7b01014ad278

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_df.hex_a3.Thm_Formalism_L2_Col_clPf_main
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_cd.hex_04.Thm_Formalism_L2_Col_phiGS_eq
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
    (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) : PhiGSLaw P q ψ₀ χ k₀ rS r t j c' n' c n := by
  intro γ hγ κ hκ x
  by_cases hC : symPhiCond P q k₀ rS r t j c n (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x)
  · exact (clPf_main h ψ₀ χ hγ hκ x hC).2
  · have hC' : ¬ symPhiCond P q k₀ rS r t j c n
        (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap)) := by
      intro h'
      have h2 := (clPf_main h ψ₀ χ (Subgroup.inv_mem _ hγ) (Subgroup.inv_mem _ hκ) _ h').1
      have e : (γ⁻¹ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)).toLinearMap ∘ₗ (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap) ∘ₗ
          (κ⁻¹ : Sp E (n' + c') ≃ₗ[E] Sp E (n' + c')).toLinearMap = x := by
        refine LinearMap.ext fun v => ?_
        change γ.symm (γ (x (κ (κ.symm v)))) = x v
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
      rw [e] at h2
      exact hC h2
    rw [phiGS_eq, if_neg hC', phiGS_eq, if_neg hC, mul_zero]
end Formalism.L2.Col
