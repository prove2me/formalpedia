-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_finiteDimensional_chartLatQ_d1f30ebf1bcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:03:23.245837+00:00
-- url     : https://prove2.me/submissions/7bf709a3-01cf-40df-a663-95a5ef04f151

import Mathlib
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_49.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftQuotientBound
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_79.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneSectionBound
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
import Theorems.hex_70.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartDenominator_proof_bf9949ab67ca
import Theorems.hex_a5.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneSectionBound_proof_0c004579f196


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
  {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (hfin : SectionLatticeFinite.Statement) (hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0)
    (b : K → ℤ) : FiniteDimensional ℚ (chartLatQ y b 1) := by
  obtain ⟨S, hS⟩ := hfin K ι Ω y b 1 hy
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℚ (S : Set Ω)) fun s hs => ?_
  obtain ⟨N, hN, hNs⟩ := ChartDenominator.proof K ι Ω y b 1 s hs
  rw [← hS] at hNs
  have hZ : (N : Ω) * s ∈ Submodule.span ℤ (S : Set Ω) :=
    (AddSubgroup.closure_le (K := (Submodule.span ℤ (S : Set Ω)).toAddSubgroup)).mpr
      Submodule.subset_span hNs
  have hQ : (N : Ω) * s ∈ Submodule.span ℚ (S : Set Ω) := Submodule.span_le_restrictScalars ℤ ℚ _ hZ
  have hN0 : (N : Ω) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hs' : s = ((N : ℚ)⁻¹) • ((N : Ω) * s) := by
    rw [Rat.smul_def]
    push_cast
    field_simp
  rw [hs']
  exact Submodule.smul_mem _ _ hQ
end GroundTheory.Heights₂.Heights.HilbertSamuel
