-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_exists_pow_mul_inv_mem_latOf_8b7d53045197
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:57:56.387966+00:00
-- url     : https://prove2.me/submissions/acfcb0bd-bf4a-4e19-86fe-25891d0535ce

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
  {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
  {y₁ : (Σ k, ι₁ k) → Ω} {y₀ : (Σ k, ι₀ k) → Ω} {k₀ : K₀} {N N' : ℕ} {e : ι₀ k₀ ≃ Fin (N + 1)}
  {x' : Fin (N' + 1) → Ω}
omit [Fintype K₁] [∀ k, Fintype (ι₁ k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
theorem _root_.solution (β : K₀ → ℤ) (i : Fin (N + 1))
    (f : ReciprocityTheory.ChartRestriction.G.Geo.chartRing S (baseVec y₀ k₀ e) i) {d : ∀ k, ι₀ k}
    (hdle : chartRingOver S y₀ d ≤ powMulMem _ (f : Ω) f.2) :
    ∃ n : ℕ, (f : Ω) ^ n * (genInv y₀ β d)⁻¹ ∈ latOf (S := S) y₀ k₀ e β i := by
  have hM : ∀ d' : ∀ k, ι₀ k, ∃ M : ℕ, (∀ k, y₀ ⟨k, d' k⟩ ≠ 0) →
      (f : Ω) ^ M * ((genInv y₀ β d)⁻¹ * genInv y₀ β d') ∈ overRing (S := S) y₀ k₀ e d' i := by
    intro d'
    by_cases hd' : ∀ k, y₀ ⟨k, d' k⟩ ≠ 0
    · have hfB : (f : Ω) ∈ overRing (S := S) y₀ k₀ e d' i := chartRing_le_overRing d' i f.2
      have hdP : chartRingOver S y₀ d ≤ powMulMem _ (f : Ω) hfB :=
        hdle.trans (powMulMem_mono (chartRing_le_overRing d' i) f.2)
      have hd'P : chartRingOver S y₀ d' ≤ powMulMem _ (f : Ω) hfB :=
        (chartRingOver_le_overRing d' i).trans (le_powMulMem _ hfB)
      have hratio : (genInv y₀ β d)⁻¹ * genInv y₀ β d' = ∏ k, (y₀ ⟨k, d k⟩ / y₀ ⟨k, d' k⟩) ^ β k := by
        rw [inv_mul_eq_div]
        simp only [genInv]
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [zpow_neg, zpow_neg, inv_div_inv, div_zpow]
      have hrP : (genInv y₀ β d)⁻¹ * genInv y₀ β d' ∈ powMulMem _ (f : Ω) hfB := by
        rw [hratio]
        refine Subalgebra.prod_mem _ fun k _ => zpow_mem_of_inv_mem _ ?_ ?_ _
        · exact hd'P (div_mem_chartRingOver d' k _)
        · rw [inv_div]; exact hdP (div_mem_chartRingOver d k _)
      obtain ⟨M, hM⟩ := hrP
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hd'⟩
  choose M hM using hM
  refine ⟨∑ d', M d', fun d' hd' => ?_⟩
  rw [mul_assoc]
  exact pow_mul_mem_of_le _ (chartRing_le_overRing d' i f.2)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d')) (hM d' hd')
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
