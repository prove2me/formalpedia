-- Prove2me | solution 2 for GlobalTheory.HilbertSamuel.Model.exists_regen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:48:39.042666+00:00
-- url     : https://prove2.me/submissions/bbec2c6d-58ea-45a5-942d-c780e772c042

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
import Theorems.hex_b2.hex_c5.Thm_GlobalTheory_HilbertSamuel_Model_exists_intGens
import Theorems.hex_a5.hex_8a.Thm_GlobalTheory_Adelic_projTuple_spans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Model
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
namespace GlobalTheory.HilbertSamuel.Model
theorem _root_.solution : ∃ (n : ℕ) (w : Fin n → Fin G.N → F) (hw : _) (Λ : ℝ),
    (regen G w hw Λ).ShortGenerators ∧ (regen G w hw Λ).lattice = G.lattice := by
  obtain ⟨n, w, h⟩ := exists_intGens G
  have hm (k) : w k ∈ G.lattice := h.le (Submodule.subset_span ⟨k, rfl⟩)
  have hl : Submodule.span (𝓞 F) (Set.range w) = G.lattice :=
    le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hm))
      fun u hu => Submodule.span_le_restrictScalars ℤ (𝓞 F) _ (h.ge hu)
  have hw : Submodule.span F (Set.range w) = ⊤ := by
    rw [← Submodule.span_span_of_tower (𝓞 F), hl, HermSys.lattice, Submodule.span_span_of_tower]
    exact G.geom.alg.spans
  refine ⟨n, w, hw, 1 + ∑ k, ∑ σ : F →+* ℂ, G.normAt σ (w k), ⟨fun u hu => h.ge (hl.le hu), fun k σ => ?_, ?_⟩, hl⟩
  · have h0 (k) (σ : F →+* ℂ) : 0 ≤ G.normAt σ (w k) := Real.sqrt_nonneg _
    exact ((Finset.single_le_sum (fun σ _ => h0 k σ) (Finset.mem_univ σ)).trans
      (Finset.single_le_sum (f := fun k => ∑ σ : F →+* ℂ, G.normAt σ (w k))
        (fun k _ => Finset.sum_nonneg fun σ _ => h0 k σ) (Finset.mem_univ k))).trans (le_add_of_nonneg_left zero_le_one)
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
end GlobalTheory.HilbertSamuel.Model
