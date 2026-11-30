-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_exists_chart__9df30e598757
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:00.40715+00:00
-- url     : https://prove2.me/submissions/6b805fdf-0b75-433b-9870-e616dbf2de54

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf
import Theorems.hex_72.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_locIn_comap_le_fracSub_ba41165de2be

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
omit [Fintype K₁] [∀ k, Fintype (ι₁ k)] [Fintype K₀] [DecidableEq K₀] [∀ k, Fintype (ι₀ k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
theorem _root_.solution (hsame : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y₁ (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x')) {i' : Fin (N' + 1)}
    (hi' : x' i' ≠ 0) (i : Fin (N + 1)) (P : Ideal (pairRing S x' (baseVec y₀ k₀ e) i' i)) [P.IsPrime] :
    ∃ c₁ : ∀ k, ι₁ k, (∀ k, y₁ ⟨k, c₁ k⟩ ≠ 0) ∧
      chartRingOver S y₁ c₁ ≤ fracSub (pairRing S x' (baseVec y₀ k₀ e) i' i) P := by
  have hC' : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => i') ≤ pairRing S x' (baseVec y₀ k₀ e) i' i :=
    Algebra.adjoin_le (by rintro _ ⟨⟨⟨⟩, a⟩, rfl⟩; exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩))
  have hz : IndefiniteRowSideFullHecke.Kleiman2.locIn _ (P.comap (Subalgebra.inclusion hC')) ∈ IndefiniteRowSideFullHecke.Kleiman2.modelPts S y₁ := by
    rw [hsame]
    exact ⟨fun _ => i', fun _ => hi', _, inferInstance, rfl⟩
  obtain ⟨c₁, hc₁, p₁, hp₁, hz₁⟩ := hz
  refine ⟨c₁, hc₁, fun r hr => ?_⟩
  have := hp₁
  have hr' := subset_locIn _ p₁ hr
  rw [← hz₁] at hr'
  exact locIn_comap_le_fracSub hC' P r hr'
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
