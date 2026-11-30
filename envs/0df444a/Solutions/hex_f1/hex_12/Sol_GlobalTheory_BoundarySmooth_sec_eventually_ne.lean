-- Prove2me | solution 1 for GlobalTheory.BoundarySmooth.sec_eventually_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:40:12.528852+00:00
-- url     : https://prove2.me/submissions/4dc5576b-d987-4d62-8669-77eb826eba98

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmooth
import Theorems.hex_67.hex_4f.Thm_GlobalTheory_BoundarySmooth_sec_continuousAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.BoundarySmooth
variable {d : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.BoundarySmooth
theorem _root_.solution (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ)
    (hs : IsSection A L s) (y0 : X) (h0 : s y0 y0 ≠ 0) : ∀ᶠ z in 𝓝 y0, s z z ≠ 0 := by
  filter_upwards [(sec_continuousAt A L s hs y0).eventually_ne h0,
    (L.isOpen_U y0).mem_nhds (L.mem_U y0)] with z hz hzU
  intro hzz
  have := hs.2 z y0 z ⟨L.mem_U z, hzU⟩
  rw [hzz, norm_zero, zero_mul] at this
  have hpos : 0 < ‖s y0 z‖ * Real.exp (-L.φ y0 z) :=
    mul_pos (norm_pos_iff.mpr hz) (Real.exp_pos _)
  linarith
end GlobalTheory.BoundarySmooth
