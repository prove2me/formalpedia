-- Prove2me | solution 2 for Kyprianou.Ch02.compensatedSmallJumpLimitCompletedL2VersionV1_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:50:33.816574+00:00
-- url     : https://prove2.me/submissions/bb9f1f03-ffd5-40af-8040-fa4f49a48819

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch02.compensatedSmallJumpLimitCompletedL2VersionV1
-- Original proof   : submission 029cb235-ace9-48a8-b3bd-5c3d52adcf93 by pageman (2026-12-10T08:15:31.487877+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of pageman.
--

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_f3.hex_1d.Thm_Kyprianou_Ch02_compensatedSmallJumpLimitExistsWithMartingaleV1_clean
import Theorems.hex_68.hex_09.Thm_Kyprianou_Ch02_compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1_clean

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

noncomputable section

/-!
  The completed-L2 version of the compensated small-jump limit.

  INTERFACE (the wormhole).  The completed Poisson filtration is UNIQUE.
  Clause 4 of `IsCompletedPoissonFiltration` makes it the LEAST filtration that contains
  the past strip counts, the null measurable sets, and is right-continuous.  Two filtrations
  with those three properties therefore dominate each other and are equal.

  That single fact converts the Proved donor `compensatedSmallJumpLimitExistsWithMartingaleV1_clean`,
  which produces an existential filtration, into a statement about the filtration given in
  the hypotheses: the donor's filtration IS the given one.

  With the filtration pinned, the Proved donor
  `compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1_clean` applied to that witness
  supplies a strongly adapted version of it, and Mathlib's `Martingale.congr` and
  `MemLp.ae_eq` transfer the martingale property and the L2 bound across the a.e. equality.

  WHAT DOES NOT TRANSPLANT: nothing of the donor's content is re-derived; the two donors are
  used as published, and the only new reasoning is the uniqueness of the filtration.
-/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ)
    (M : ℝ≥0 → Ω → ℝ)
    (hzero : M 0 = fun _ => 0)
    (huniform :
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ)) :
    ∃ (M' : ℝ≥0 → Ω → ℝ),
      (M' 0 = fun _ => 0) ∧
      MeasureTheory.StronglyAdapted ℱ M' ∧
      MeasureTheory.Martingale M' ℱ P ∧
      (∀ t : ℝ≥0, MemLp (M' t) 2 P) ∧
            ∀ T : ℝ≥0, 0 < T →
              ∃ ε : ℕ → ℝ,
                StrictAnti ε ∧
                (∀ n, 0 < ε n ∧ ε n < 1) ∧
                Tendsto ε Filter.atTop (nhds 0) ∧
                (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
                  ∃ n₀ : ℕ, ∀ n ≥ n₀,
                    ∀ t : ℝ≥0, t ≤ T →
                      |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                          M' t ω| < δ)
    := by
  -- 1. the Proved donor: a witness V, a completed Poisson filtration, martingale, L2, uniform limit
  obtain ⟨V, ℱ', hV0, hℱ', hmartV, hL2V, huniformV⟩ :=
    Kyprianou.Ch02.compensatedSmallJumpLimitExistsWithMartingaleV1_clean
      P levyMeasure hlevyMeasure N
  -- 2. the completed Poisson filtration is unique: clause 4 of each side
  have huniq : ℱ' = ℱ := by
    have h1 : ℱ' ≤ ℱ := hℱ'.2.2.2 ℱ hℱ.1 hℱ.2.1 hℱ.2.2.1
    have h2 : ℱ ≤ ℱ' := hℱ.2.2.2 ℱ' hℱ'.1 hℱ'.2.1 hℱ'.2.2.1
    exact le_antisymm h1 h2
  rw [huniq] at hmartV
  -- 3. the strongly adapted version of the very same witness
  obtain ⟨M', hM'0, hSA, hM'V⟩ :=
    Kyprianou.Ch02.compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1_clean
      P levyMeasure hlevyMeasure N ℱ hℱ V hV0 huniformV
  -- 4. the a.e. equality, read per time
  have heq : ∀ t : ℝ≥0, V t =ᵐ[P] M' t := by
    intro t
    exact Filter.Eventually.mono hM'V (fun ω h => (h t).symm)
  refine ⟨M', hM'0, hSA, ?_, ?_, ?_⟩
  -- 5. the martingale property transfers across the a.e. equality
  · exact hmartV.congr hSA heq
  -- 6. the L2 bound transfers across the a.e. equality
  · intro t
    exact MemLp.ae_eq (heq t) (hL2V t)
  -- 7. the uniform limit property transfers across the a.e. equality
  · intro T hT
    obtain ⟨ε, hεa, hε01, hεt, hclose⟩ := huniformV T hT
    refine ⟨ε, hεa, hε01, hεt, ?_⟩
    refine (Filter.Eventually.and hclose hM'V).mono (fun ω h => ?_)
    intro δ hδ
    obtain ⟨n₀, hn₀⟩ := h.1 δ hδ
    refine ⟨n₀, fun n hn t ht => ?_⟩
    have hEq : M' t ω = V t ω := h.2 t
    rw [hEq]
    exact hn₀ n hn t ht

end