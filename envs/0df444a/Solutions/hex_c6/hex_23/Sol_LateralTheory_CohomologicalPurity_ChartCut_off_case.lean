-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.ChartCut.off_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:39:56.97648+00:00
-- url     : https://prove2.me/submissions/f0074ed0-68e6-4472-afe5-565a9e80f73d

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Theorems.hex_ab.hex_ec.Thm_LateralTheory_CohomologicalPurity_ChartCut_chart_top
import Theorems.hex_14.hex_35.Thm_LateralTheory_CohomologicalPurity_ChartCut_shrink

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ChartCut
namespace LateralTheory.CohomologicalPurity.ChartCut
theorem _root_.solution (d : ℕ) {X : Scheme.{0}} (I : X.IdealSheafData) (V : X.affineOpens) (x : X) (hx : x ∈ V.1)
    (h : ¬ I.ideal V ≤ (V.2.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ V' : X.affineOpens, x ∈ V'.1 ∧ V'.1 ≤ V.1 ∧ (I.ideal V').FG ∧ Chart d Γ(X, V'.1) (I.ideal V') := by
  obtain ⟨f, hfI, hf⟩ := SetLike.not_le_iff_exists.mp h
  obtain ⟨V', _, hx', hle, _, hI⟩ := shrink I V x hx f hf
  have ht : I.ideal V' = ⊤ := by
    rw [hI]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hfI) (IsLocalization.Away.algebraMap_isUnit f)
  refine ⟨V', hx', hle, ?_, ?_⟩
  · rw [ht]; exact Ideal.fg_top _
  · rw [ht]; exact chart_top d _
end LateralTheory.CohomologicalPurity.ChartCut
