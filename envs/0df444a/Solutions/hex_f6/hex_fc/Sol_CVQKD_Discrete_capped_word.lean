-- Prove2me | solution 1 for CVQKD.Discrete.capped_word
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:28:04.797437+00:00
-- url     : https://prove2.me/submissions/36b0644c-1906-4478-8948-8e22366f361c

import Definitions.hex_82.hex_10.Def_CVQKD_Discrete_Matching_Cells
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_44.hex_7a.Def_CVQKD_Discrete_Projection_Shrink
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_bf.hex_3e.Thm_CVQKD_Discrete_capped_positive
import Theorems.hex_8f.hex_b2.Thm_CVQKD_Discrete_word_formula

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable (D : Instrument H J E)

theorem solution [SeparableSpace E] {f : Sample n m → HermitianTC E}
    (hp : ∀ z, Positive (f z)) (y : Outcome n) :
    operator (wordMarginal (capped (sampleMeasure n m) f) y) ≤
      operator (wordMarginal f y) := by
  rw [word_formula _ (capped_positive _ hp),word_formula _ hp]
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  rw [map_sum,map_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [capped,map_smul]
  exact smul_le_of_le_one_left (by rw [nonneg_iff_isPositive]; exact hp _)
    (pow_le_one₀ (shrink_range _).1.le (shrink_range _).2)
