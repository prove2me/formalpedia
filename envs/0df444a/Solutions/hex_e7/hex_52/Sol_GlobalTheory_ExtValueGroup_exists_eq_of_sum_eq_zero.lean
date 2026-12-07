-- Prove2me | solution 1 for GlobalTheory.ExtValueGroup.exists_eq_of_sum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:44:54.724505+00:00
-- url     : https://prove2.me/submissions/96873d8a-a7a5-41fa-b7e9-b4cf752b617d

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRational
import Theorems.hex_0f.hex_46.Thm_GlobalTheory_ExtValueGroup_sum_lt
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.ExtValueGroup
namespace GlobalTheory.ExtValueGroup
theorem _root_.solution {K ι : Type} [Field K] (w : AbsoluteValue K ℝ)
    (hw : ∀ x y, w (x + y) ≤ max (w x) (w y)) (f : ι → K) (s : Finset ι) (hs : s.Nonempty)
    (hf : ∀ j ∈ s, f j ≠ 0) (h0 : ∑ j ∈ s, f j = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ w (f i) = w (f j) := by
  classical
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => w (f j)) hs
  by_contra hc
  push Not at hc
  have h1 : w (∑ j ∈ s.erase i, f j) < w (f i) := by
    refine sum_lt w hw f _ (w.pos (hf i hi)) _ fun j hj => ?_
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    exact lt_of_le_of_ne (hmax j hjs) (hc j hjs i hi hji)
  rw [← Finset.add_sum_erase s f hi] at h0
  have h2 : ∑ j ∈ s.erase i, f j = - f i := by linear_combination h0
  rw [h2, w.map_neg] at h1
  exact lt_irrefl _ h1
end GlobalTheory.ExtValueGroup
