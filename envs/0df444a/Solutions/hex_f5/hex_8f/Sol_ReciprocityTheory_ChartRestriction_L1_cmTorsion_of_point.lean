-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.cmTorsion_of_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:18:06.235373+00:00
-- url     : https://prove2.me/submissions/1500d06b-cb1e-4a1e-986b-88a1b0ed84bc

import Mathlib
import Definitions.hex_6b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorMain
import Definitions.hex_67.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ScaledTorsionPointNonsingular
import Definitions.hex_e6.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ExistsFinitePartOneIdeleSplitCongruenceQuotient
import Definitions.hex_4e.hex_02.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorStatus
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_c8.hex_c9.Thm_ReciprocityTheory_ChartRestriction_L1_integral_of_not_mem_formalGroup
import Theorems.hex_76.hex_ff.Thm_ReciprocityTheory_ChartRestriction_L1_tor_kur
import Theorems.hex_26.hex_3e.Thm_ReciprocityTheory_ChartRestriction_L1_torsion_not_mem_formalGroup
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
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM Formalism.ELL WeierstrassCurve
open Formalism.L2.Th1.E (px py IntCurve)
open Formalism.L2.Th1.A (shortW)
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (hpt : TorPt) : CM4 := by
  intro d L _ _ _ l _ hl _ ι lam hlam m2 m3 n2 n3 hΔ z N hN0 hN hz hz0
  have hg : GoodPair l (lam ^ 4 * ι L.g₂) (lam ^ 6 * ι L.g₃) := ⟨hl, m2, m3, n2, n3, hΔ⟩
  obtain ⟨h, hNP⟩ := hpt l L ι lam hlam z N hz hz0
  have hP0 : (Affine.Point.some _ _ h) ≠ 0 := Affine.Point.some_ne_zero h
  obtain ⟨hx, hy⟩ := tor_kur hg _ N hN0 hN hNP hP0
  obtain ⟨-, ix, iy⟩ := integral_of_not_mem_formalGroup hg _ (torsion_not_mem_formalGroup hg _ N hN hNP hP0)
  have hx' : lam ^ 2 * ι (L.weierstrassP z) ∈ MaximalUnramifiedExtension l := hx
  have hy' : lam ^ 3 * ι (L.derivWeierstrassP z) / 2 ∈ MaximalUnramifiedExtension l := hy
  have ix' : ‖lam ^ 2 * ι (L.weierstrassP z)‖ ≤ 1 := ix
  have iy' : ‖lam ^ 3 * ι (L.derivWeierstrassP z) / 2‖ ≤ 1 := iy
  have e : lam ^ 3 * ι (L.derivWeierstrassP z) = 2 * (lam ^ 3 * ι (L.derivWeierstrassP z) / 2) := by
    ring
  have h2 : ‖(2 : ℂ_[l])‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_natCast_le_one ℂ_[l] 2
  refine ⟨hx', ?_, ix', ?_⟩
  · rw [e]
    exact mul_mem (by simp) hy'
  · rw [e, norm_mul]
    exact mul_le_one₀ h2 (norm_nonneg _) iy'
end ReciprocityTheory.ChartRestriction.L1
