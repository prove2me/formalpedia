-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_resPt_584ad6e85ad5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:33:04.160923+00:00
-- url     : https://prove2.me/submissions/eb018cbd-5fb4-4c57-8338-96f1a0e69bb8

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Theorems.hex_4b.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_lift_mem_pts_b05642f0c8aa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
theorem _root_.solution (d : HSMDatum D Ω κ) {β : Type*} [TopologicalSpace β]
    {g : (Ix κ → ℂ) → β} (hgc : ContinuousOn g {0}ᶜ) (hg : ∀ (c : ℂ) z, c ≠ 0 → g (c • z) = g z) :
    Continuous fun y => g (resPt d y) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have hU := (d.R.isOpen_U y₀).mem_nhds (d.R.mem_U y₀)
  have h1 : ContinuousAt (d.R.lift y₀) y₀ := (continuousOn_lift d y₀).continuousAt hU
  have h0 : d.R.lift y₀ y₀ ∈ ({0}ᶜ : Set (Ix κ → ℂ)) := (lift_mem_pts d (d.R.mem_U y₀)).1
  have h2 : ContinuousAt (fun y => g (d.R.lift y₀ y)) y₀ :=
    (hgc.continuousAt (isOpen_compl_singleton.mem_nhds h0)).comp h1
  refine h2.congr ?_
  filter_upwards [hU] with y hy
  obtain ⟨a, ha, he⟩ := resPt_eq_smul_lift d hy
  rw [he, hg a _ ha]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
