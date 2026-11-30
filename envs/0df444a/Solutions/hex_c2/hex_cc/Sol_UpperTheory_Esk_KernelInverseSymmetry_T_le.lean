-- Prove2me | solution 1 for UpperTheory.Esk.KernelInverseSymmetry.T_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:04:38.770882+00:00
-- url     : https://prove2.me/submissions/8ed711a7-5ffa-44e1-b80e-ead27e8fa8b8

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry
import Theorems.hex_18.hex_8e.Thm_UpperTheory_Esk_KernelInverseSymmetry_cK_nonneg
import Theorems.hex_49.hex_a7.Thm_UpperTheory_Esk_KernelInverseSymmetry_nrm_pos
import Theorems.hex_9f.hex_08.Thm_UpperTheory_Esk_KernelInverseSymmetry_act_out
import Theorems.hex_2a.hex_11.Thm_UpperTheory_Esk_KernelInverseSymmetry_norm_term
import Theorems.hex_28.hex_2f.Thm_UpperTheory_Esk_KernelInverseSymmetry_Kap_swap
import Theorems.hex_a4.hex_37.Thm_UpperTheory_Esk_KernelInverseSymmetry_norm_ee
import Theorems.hex_da.hex_18.Thm_UpperTheory_Esk_KernelInverseSymmetry_supp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelInverseSymmetry
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelInverseSymmetry
theorem _root_.solution (hB : B1b) (hBc : B1c) (hAx : D.Ax) (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) (p : X I × Gf) (γ : PG F) (y : D.Y) :
    ‖T D k p γ y‖ₑ ≤ {γ : PG F | γ • y.1 = (xH D p)}.indicator
      (fun γ => ENNReal.ofReal (cK k / nrm k p.1 * nrm k y.2) *
        ENNReal.ofReal (Kap k y.2 (γ⁻¹ • (zX D p) : D.Xs))) γ := by
  by_cases hγ : γ • y.1 = (xH D p)
  · rw [Set.indicator_of_mem (show γ ∈ {γ : PG F | γ • y.1 = (xH D p)} from hγ)]
    rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (cK_nonneg k hk) (nrm_pos k p.1).le) (nrm_pos k y.2).le),
      ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hn := norm_term D hB k (fun v => le_trans (by norm_num) (hk v)) γ.out p.1 y.2
    have hK : Kap k p.1 (D.act γ.out y.2) = Kap k y.2 (γ⁻¹ • (zX D p) : D.Xs) := by
      rw [act_out]
      exact Kap_swap D hB hBc k γ p.1 y.2
    rw [hK] at hn
    have hN := eq_div_of_mul_eq (nrm_pos k p.1).ne' hn
    have he := norm_ee D hAx ((D.rep y.1)⁻¹ * (D.j γ.out)⁻¹ * p.2)
    unfold T
    rw [norm_mul]
    calc _ ≤ 1 * ‖qq k p.1 (D.act γ.out y.2) * D.J k γ.out y.2‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
      _ = _ := by rw [hN]; ring
  · rw [Set.indicator_of_notMem (show γ ∉ {γ : PG F | γ • y.1 = (xH D p)} from hγ)]
    have h0 : D.ee ((D.rep y.1)⁻¹ * (D.j γ.out)⁻¹ * p.2) = 0 := by
      by_contra hne
      exact hγ (supp D γ y.1 p.2 hne)
    simp [T, h0]
end UpperTheory.Esk.KernelInverseSymmetry
