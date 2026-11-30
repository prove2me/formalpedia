-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.ChartCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:55.838896+00:00
-- url     : https://prove2.me/submissions/87334937-3ab7-463b-a0a1-c779365050ea

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Theorems.hex_14.hex_35.Thm_LateralTheory_CohomologicalPurity_ChartCut_shrink
import Theorems.hex_c6.hex_23.Thm_LateralTheory_CohomologicalPurity_ChartCut_off_case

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
theorem _root_.solution (hL : LeafLoc) (hS : LeafShrink) (hC : LeafCoord) (hN : LeafNbhd) : LeafChart := by
  intro d P x W hx
  obtain ⟨V, hxV, hVW, R, _, φ, hφ⟩ := hL d P x W hx
  by_cases h : P.ι.ker.ideal V ≤ (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal
  swap
  · obtain ⟨V', a, b, c⟩ := off_case d P.ι.ker V x hxV h
    exact ⟨V', a, b.trans hVW, c⟩
  obtain ⟨f, hf, H⟩ := hS P.e d R _ φ _ _ (V.2.primeIdealOf ⟨x, hxV⟩).isPrime h hφ
  obtain ⟨V₁, _, hx₁, hle₁, _, hI₁⟩ := shrink P.ι.ker V x hxV f hf
  have H₁ := H Γ(P.X, V₁.1)
  rw [← hI₁] at H₁
  by_cases h₁ : P.ι.ker.ideal V₁ ≤ (V₁.2.primeIdealOf ⟨x, hx₁⟩).asIdeal
  swap
  · obtain ⟨V', a, b, c⟩ := off_case d P.ι.ker V₁ x hx₁ h₁
    exact ⟨V', a, b.trans (hle₁.trans hVW), c⟩
  obtain ⟨g, hg, G⟩ := hC P.e d R _ _ _ _ (V₁.2.primeIdealOf ⟨x, hx₁⟩).isPrime h₁ H₁
  obtain ⟨V₂, _, hx₂, hle₂, _, hI₂⟩ := shrink P.ι.ker V₁ x hx₁ g hg
  obtain ⟨u, v, G₂⟩ := G Γ(P.X, V₂.1)
  rw [← hI₂] at G₂
  refine ⟨V₂, hx₂, hle₂.trans (hle₁.trans hVW), ?_, hN P.e d R _ _ _ u v G₂⟩
  rw [G₂.2]
  exact Submodule.fg_span (Set.finite_range u)
end LateralTheory.CohomologicalPurity.ChartCut
