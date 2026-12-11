-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:51:11.817986+00:00
-- url     : https://prove2.me/submissions/e9589032-f7dc-459b-b8fd-5bbeb5c340ef

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1
-- Original proof   : submission 2732d485-8a32-4eb0-9ad4-d48fec40f520 by WillR (2026-11-27T09:04:40.742318+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of WillR.
--

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Theorems.hex_d9.hex_1b.Thm_Kyprianou_Ch02_sourceFaithfulLevyItoIndependentDriversZeroStartV2
import Theorems.hex_5c.hex_f7.Thm_Kyprianou_smallJumpLimitCadlagCorrected_clean
import Theorems.hex_5c.hex_06.Thm_Kyprianou_largeJumpProcessLevy
import Theorems.hex_88.hex_de.Thm_Kyprianou_Ch02_sourceFaithfulGaussianDriftLevyZeroStartV2
import Theorems.hex_28.hex_1a.Thm_Kyprianou_Ch02_sourceFaithfulSmallJumpCharFunOfUniformV2
import Theorems.hex_9a.hex_01.Thm_Kyprianou_Ch02_sourceFaithfulLevyItoTripleIndependentOfUniformV2
import Theorems.hex_0e.hex_69.Thm_Kyprianou_ProofPreparation_three_levy_partial_sum_independent_of_levy
import Theorems.hex_7a.hex_af.Thm_Kyprianou_ProofPreparation_levy_three_sum_of_partial_independence
import Theorems.hex_a4.hex_60.Thm_Kyprianou_Ch02_sourceFaithfulLevyItoTripleExponentOfLevyComponentsV2
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson Kyprianou Kyprianou.Ch02
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Source-faithful canonical pure-jump process with its actual uniform cutoff sequence retained. -/
theorem solution (b : ℝ) (ν : Measure ℝ) (hν : IsLevyMeasure ν)
    [SigmaFinite ν] (T : NNReal) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ (N : PoissonRandomMeasure.{0,0,0} P ν) (Z : NNReal → Ω → ℝ) (e : ℕ → ℝ),
          IsLevyProcess Z P ∧
          (∀ t : NNReal, ∀ ξ : ℝ, charFun (P.map (Z t)) ξ =
            Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨b,0,ν,hν⟩ ξ)) ∧
          (∀ n, 0 < e n ∧ e n < 1) ∧ Tendsto e atTop (nhds 0) ∧
          (∀ᵐ w ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
            ∀ s : NNReal, s ≤ T + 1 →
              |b * (s : ℝ) + largeJumpProcess P ν N s w +
                compensatedSmallJumpBand P ν N (e n) s w - Z s w| < δ) := by
  obtain ⟨Ω,m,P,hP,B,N,hB0,hDrivers⟩ := sourceFaithfulLevyItoIndependentDriversZeroStartV2 ν
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure P := hP
  obtain ⟨M,F,hM,hF,hMart,hLp,hCad,hCount,hUnif⟩ := smallJumpLimitCadlagCorrected_clean P ν hν N
  let G (t : NNReal) (w : Ω) := (0 : ℝ) * B.W (t : ℝ) w - (-b) * (t : ℝ)
  let H := largeJumpProcess P ν N
  let Z (t : NNReal) (w : Ω) := G t w + H t w + M t w
  have hG : IsLevyProcess G P := sourceFaithfulGaussianDriftLevyZeroStartV2 P (-b) 0 B hB0
  have hH : IsLevyProcess H P := (largeJumpProcessLevy P ν hν N).1
  have hChar := sourceFaithfulSmallJumpCharFunOfUniformV2 P ν hν N M hM hUnif
  have hInd : IndependentLevyItoComponents P G H M :=
    sourceFaithfulLevyItoTripleIndependentOfUniformV2 P ν hν N M hM (-b) 0 B hDrivers hUnif
  have hPair := Kyprianou.ProofPreparation.three_levy_partial_sum_independent_of_levy
    P G H M hG hH hM hInd
  have hZ : IsLevyProcess Z P :=
    Kyprianou.ProofPreparation.levy_three_sum_of_partial_independence P G H M hG hH hM hInd hPair
  have hZChar := sourceFaithfulLevyItoTripleExponentOfLevyComponentsV2
    (-b) 0 ν hν P B N G H M (fun _ _ => rfl) (fun _ _ => rfl) hChar hG hH hM hInd
  obtain ⟨e,_,he,ht,hU⟩ := hUnif (T + 1) (by positivity)
  refine ⟨Ω,m,P,hP,N,Z,e,hZ,?_,he,ht,?_⟩
  · intro t ξ
    simpa only [Z,neg_neg,zero_pow (by decide : (2 : ℕ) ≠ 0)] using hZChar t ξ
  · filter_upwards [hU] with w hw
    intro δ hδ
    obtain ⟨n₀,hn⟩ := hw δ hδ
    refine ⟨n₀,fun n hnn s hs => ?_⟩
    have h := hn n hnn s hs
    dsimp [Z,G,H]
    simp only [zero_mul,zero_sub,neg_mul,neg_neg]
    convert h using 2 <;> ring
