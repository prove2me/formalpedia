-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_isSmoothHerm_graphLine_2c6232783162
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:38.578926+00:00
-- url     : https://prove2.me/submissions/d69243c6-19c7-4fe5-a6c9-3fc547155bef

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
import Theorems.hex_8f.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_isOpen_blocks_1e5899857f06
import Theorems.hex_4e.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_newSq_38d703d32917
import Theorems.hex_5c.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_contDiff_oldPart_f7503c2196a7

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
theorem _root_.solution {S : ((Σ k, ι k) → ℂ) → ℝ}
    (hSp : ∀ x : (Σ k, ι k) → ℂ, (∀ k, ∃ i, x ⟨k, i⟩ ≠ 0) → 0 < S x)
    (hSt : ∀ (c : K → ℂ) (x : (Σ k, ι k) → ℂ), (∀ k, c k ≠ 0) → S (fun p => c p.1 * x p) = S x) {N : ℕ}
    (hSs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S {x | ∀ k, ∃ i, x ⟨k, i⟩ ≠ 0}) :
    IsSmoothHerm (graphLine S hSp hSt N) := by
  intro z hz
  have hx : basePart₂ z ∈ {x : (Σ k, ι k) → ℂ | ∀ k, ∃ i, x ⟨k, i⟩ ≠ 0} := fun k => hz (some k)
  have hS : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => S (basePart₂ z)) z :=
    (hSs.contDiffAt (isOpen_blocks.mem_nhds hx)).comp z contDiff_oldPart.contDiffAt
  show ContDiffWithinAt ℝ _ (fun z => Real.sqrt (addedBlockNormSq z) / Real.sqrt (S (basePart₂ z))) _ z
  exact ((contDiff_newSq.contDiffAt.sqrt (newSq_pos hz).ne').div (hS.sqrt (hSp _ hx).ne')
    (Real.sqrt_pos.mpr (hSp _ hx)).ne').contDiffWithinAt
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
