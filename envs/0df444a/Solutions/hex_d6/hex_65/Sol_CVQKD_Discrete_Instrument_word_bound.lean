-- Prove2me | solution 1 for CVQKD.Discrete.Instrument.word_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:16.02732+00:00
-- url     : https://prove2.me/submissions/96555322-3dd2-4da5-8eb1-e0f13824aa2a

import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
open CVQKD.Invariant
variable {n m l : ℕ} {J H E : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open CVQKD.Discrete.Instrument

theorem solution (D : Instrument H J E)
    (w : J → Words n m → H) (p : Words n m → Prop) (ρ : HermitianTC H) (a : ℝ)
    (h : ∀ j, (∑ r, rankOne ℂ (w j r) (w j r)) ≤ a • operator ρ) :
    operator (∑ r, if p r then
      ∑ j, diagonalBlock j (D.apply (rankOneHermitian (w j r))) else 0) ≤
        a • operator (D.reference ρ) := by
  let f := fun j r => diagonalBlock j (D.apply (rankOneHermitian (w j r)))
  refine le_trans (b := operator (∑ r, ∑ j, f j r)) ?_ ?_
  · rw [map_sum,map_sum]
    apply Finset.sum_le_sum
    intro r _
    split
    · exact le_rfl
    · rw [map_zero,nonneg_iff_isPositive]
      exact positive_finite_sum _ (fun j => diagonalBlock_positive j
        (D.apply_positive (rankOneHermitian_positive _)))
  · rw [Finset.sum_comm,Instrument.reference,map_sum,map_sum,Finset.smul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hb : Positive (a • ρ - ∑ r, rankOneHermitian (w j r)) := by
      rw [← operator_le_iff_positive_sub,map_smul,map_sum]
      exact h j
    have hu := diagonalBlock_positive j (D.apply_positive hb)
    simp only [map_sub,map_sum,map_smul] at hu
    rw [← operator_le_iff_positive_sub,map_smul] at hu
    exact hu
