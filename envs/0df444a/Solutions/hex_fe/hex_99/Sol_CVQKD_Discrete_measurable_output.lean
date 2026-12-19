-- Prove2me | solution 1 for CVQKD.Discrete.measurable_output
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:54:15.649978+00:00
-- url     : https://prove2.me/submissions/355cf95a-090d-4ae2-95fa-8eaacd365dc5

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_46.hex_5d.Def_CVQKD_Discrete_Protocol_Exclusion
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_1f.hex_fe.Thm_CVQKD_Discrete_ScoreTest_measurable_accepted
import Theorems.hex_e5.hex_e6.Thm_CVQKD_Discrete_output_eq

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]
variable (D : Instrument H J E) (U : J → ModeUnitary n)

theorem solution (ψ : Joint n H) : StronglyMeasurable (outputField T L D U ψ) := by
  let f (r : Words n m) (y : Outcome n) := outputField T L D U ψ (y,r)
  have hm (r : Words n m) : StronglyMeasurable (f r) := by
    unfold f
    simp_rw [output_eq]
    exact (continuous_finsetSum _ (fun j _ => (diagonalBlock j).continuous.comp
      (D.apply.continuous.comp (continuous_rankOneHermitian.comp
        (continuous_sampleVector L (U j) ψ r))))).stronglyMeasurable.indicator
          (T.measurable_accepted r)
  have he : outputField T L D U ψ = fun z : Sample n m =>
      ∑ r, {z : Sample n m | z.2 = r}.indicator (fun z => f r z.1) z := by
    funext z
    simp [Set.indicator,f]
  rw [he]
  exact Finset.univ.stronglyMeasurable_fun_sum fun r _ =>
    ((hm r).comp_measurable measurable_fst).indicator
      (measurable_snd (measurableSet_singleton r))
