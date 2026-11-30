-- Prove2me | solution 1 for Formalism.L2.Th1.E.cm_integrality_of_torsion_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:10:22.742394+00:00
-- url     : https://prove2.me/submissions/c4bd238f-d4f7-4edb-b9a2-7ab040697a20

import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_fb.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_CmIntegralityOfTorsionPoints
import Theorems.hex_96.hex_05.Thm_Formalism_L2_Th1_E_ScaledModelNorms_dwp_scale
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two
import Theorems.hex_f7.hex_09.Thm_Formalism_L2_Th1_E_ScaledModelNorms_intCurve_short
import Theorems.hex_24.hex_ff.Thm_Formalism_L2_Th1_E_ScaledModelNorms_px_ptOf
import Theorems.hex_ab.hex_d4.Thm_Formalism_L2_Th1_E_ScaledModelNorms_py_ptOf
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_F_homogeneity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1
namespace Formalism.L2.Th1.E
theorem _root_.solution (hP : PtOfInt) : CMIntegrality := by
  intro L l _ hl ι lam hlam h2 h3 hD z N hN hlN hNz hz
  have hμ0 : ι.symm lam ≠ 0 := by simpa using hlam
  have hc : (ι.symm lam)⁻¹ ≠ 0 := inv_ne_zero hμ0
  obtain ⟨hmem, -, -, hwp, -, -, -, -, -, hg2, hg3⟩ := F.homogeneity L (ι.symm lam)⁻¹ hc
  have hιc : ι (ι.symm lam)⁻¹ = lam⁻¹ := by simp
  have hg2' : ι (F.scalePair L (ι.symm lam)⁻¹ hc).g₂ = lam ^ 4 * ι L.g₂ := by
    rw [hg2, map_mul, map_inv₀, map_pow, hιc, inv_pow, inv_inv]
  have hg3' : ι (F.scalePair L (ι.symm lam)⁻¹ hc).g₃ = lam ^ 6 * ι L.g₃ := by
    rw [hg3, map_mul, map_inv₀, map_pow, hιc, inv_pow, inv_inv]
  have hInt : IntCurve (curveL l (F.scalePair L (ι.symm lam)⁻¹ hc) ι) := by
    unfold curveL
    rw [hg2', hg3']
    exact ScaledModelNorms.intCurve_short l hl _ _ h2 h3 hD
  have hcz : (ι.symm lam)⁻¹ * z ∉ (F.scalePair L (ι.symm lam)⁻¹ hc).lattice := by
    rw [hmem, inv_mul_cancel_left₀ hc]; exact hz
  have hNcz : (N : ℂ) * ((ι.symm lam)⁻¹ * z) ∈ (F.scalePair L (ι.symm lam)⁻¹ hc).lattice := by
    rw [hmem, mul_left_comm, inv_mul_cancel_left₀ hc]; exact hNz
  obtain ⟨hx, hy⟩ := hP l (F.scalePair L (ι.symm lam)⁻¹ hc) ι hInt _ N hN hlN hNcz hcz
  have hΔ : (curveL l (F.scalePair L (ι.symm lam)⁻¹ hc) ι).Δ ≠ 0 := by
    intro h0
    have := hInt.2.2.2.2.2
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  rw [ScaledModelNorms.px_ptOf l _ ι hΔ _ hcz, hwp, map_mul, map_inv₀, map_pow, hιc, inv_pow, inv_inv] at hx
  rw [ScaledModelNorms.py_ptOf l _ ι hΔ _ hcz, ScaledModelNorms.dwp_scale L _ hc, norm_div, ScaledModelNorms.norm_two l hl, div_one,
    map_mul, map_inv₀, map_pow, hιc, inv_pow, inv_inv] at hy
  exact ⟨hx, hy⟩
end Formalism.L2.Th1.E
