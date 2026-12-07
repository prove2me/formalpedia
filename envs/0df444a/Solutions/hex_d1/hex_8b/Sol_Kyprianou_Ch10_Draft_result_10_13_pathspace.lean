-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_13_pathspace
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T19:01:22.759455+00:00
-- url     : https://prove2.me/submissions/f1318fd2-240b-49ce-a06c-6fc0bf751ff5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_0f.hex_e7.Thm_Kyprianou_Ch10_Grey_actual_scaled_branching_martingale
import Theorems.hex_4b.hex_2c.Thm_Kyprianou_Ch10_Grey_finite_horizon_size_biased_laws_compatible
import Theorems.hex_09.hex_5b.Thm_Kyprianou_Ch10_Grey_canonical_population_horizon_laws
import Theorems.hex_28.hex_c3.Thm_Kyprianou_Ch10_Grey_reconstructed_population_horizon_laws
import Theorems.hex_21.hex_58.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_triplet
import Theorems.hex_ae.hex_80.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_equals_derivative_gap
import Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment
import Theorems.hex_52.hex_2d.Thm_Kyprianou_Ch10_Draft_pathspace_cbi_realisation
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)
open Kyprianou.Ch10.Grey

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      ∀ x : Time, 0 < x →
        ∃ (ν : Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
          (I : Immigration.Parameters) (B : Immigration.CBIRaw (Time → Mass))
          (u : Time → Time → Time),
          IsProbabilityMeasure ν ∧
          (∀ t : Time, Measurable (fun p => U p t)) ∧
          (∀ t : Time, ν.map (fun p => fun s : Iic t => U p s) =
            ((Y.law x).withDensity (populationDensity Y ρ x t)).map
              (fun w => fun s : Iic t => Y.process s.1 w)) ∧
          B.state = (fun (t : Time) (p : Time → Mass) => U p t) ∧
          B.original x = ν ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ →
            Immigration.phi I θ =
              ENNReal.ofReal
                (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r))
                  (θ : ℝ) - ρ)) ∧
          Immigration.HasCBILaplace B I u := by
  intro Ω m
  letI mΩ : MeasurableSpace Ω := m
  intro Y T ρ hB hM hCd hIdent hk hρ hn x hx
  -- The cumulant supplied by the identified mechanism, as a Time → Time → Time map.
  -- (Destructure a copy: `obtain` consumes its source hypothesis.)
  have hIdentCopy := hIdent
  obtain ⟨uR, _huODE, huLap⟩ := hIdentCopy
  let u : Time → Time → Time := fun t θ => Real.toNNReal (uR (t : ℝ) θ)
  have hu : ∀ (y t θ : Time), laplace Y y t θ = expNegMass (u t θ) (y : Mass) :=
    fun y t θ => huLap y t θ
  -- Immigration parameters from the size-biased triplet.
  have hFL : FiniteLargeJumpFirstMoment T :=
    (finite_slope_iff_large_jump_first_moment T).mp ⟨ρ, hρ⟩
  obtain ⟨I, _hIdrift, _hIjumps, hIphi⟩ := size_biased_immigration_triplet T hFL
  -- Canonical path-space horizon laws at every positive initial mass.
  -- Stated with the implication inside the existential so `choose` yields a
  -- plain family νfam : Time → Measure (Time → Mass).
  have key : ∀ y : Time, ∃ ν : Measure (Time → Mass),
      0 < y → IsProbabilityMeasure ν ∧
      ∀ t : Time, ν.map (fun p => fun s : Iic t => p s) =
        ((Y.law y).withDensity (populationDensity Y ρ y t)).map
          (fun w => fun s : Iic t => Y.process s.1 w) := by
    intro y
    by_cases hy : 0 < y
    · obtain ⟨F, hF, hMart⟩ :=
        actual_scaled_branching_martingale Y T hB hM hIdent hk ρ hρ hn y hy
      obtain ⟨hQ, hCons0⟩ := finite_horizon_size_biased_laws_compatible Y ρ y hy F hMart
      have hCons (s t : Time) (hst : s ≤ t) (A : Set Ω)
          (hA : MeasurableSet[naturalPast Y s] A) :
          ((Y.law y).withDensity (populationDensity Y ρ y t)) A =
            ((Y.law y).withDensity (populationDensity Y ρ y s)) A :=
        hCons0 s t hst A ((hF s).symm ▸ hA)
      obtain ⟨ν, hνprob, hνlaw⟩ := canonical_population_horizon_laws Y
        (fun t => (Y.law y).withDensity (populationDensity Y ρ y t)) hQ hCons
      exact ⟨ν, fun _ => ⟨hνprob, hνlaw⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose νfam hνfam using key
  -- The canonical cadlag reconstruction, with the same formula at every mass.
  let d : Time → ℕ → Time :=
    fun t n => (Nat.ceil ((t : ℝ) * (2 : ℝ) ^ n) : Time) / (2 : Time) ^ n
  let U : (Time → Mass) → Time → Mass :=
    fun p t => limsup (fun n : ℕ => p (min (d t n) (t + 1))) atTop
  have hU : ∀ y : Time, 0 < y →
      (∀ t : Time, Measurable (fun p => U p t)) ∧
      ∀ t : Time, (νfam y).map (fun p => fun s : Iic t => U p s) =
        ((Y.law y).withDensity (populationDensity Y ρ y t)).map
          (fun w => fun s : Iic t => Y.process s.1 w) := by
    intro y hy
    obtain ⟨_hνprob, hνlaw⟩ := hνfam y hy
    obtain ⟨F, hF, hMart⟩ := actual_scaled_branching_martingale Y T hB hM hIdent hk ρ hρ hn y hy
    obtain ⟨hQ, hCons0⟩ := finite_horizon_size_biased_laws_compatible Y ρ y hy F hMart
    have hCons (s t : Time) (hst : s ≤ t) (A : Set Ω)
        (hA : MeasurableSet[naturalPast Y s] A) :
        ((Y.law y).withDensity (populationDensity Y ρ y t)) A =
          ((Y.law y).withDensity (populationDensity Y ρ y s)) A :=
      hCons0 s t hst A ((hF s).symm ▸ hA)
    exact reconstructed_population_horizon_laws Y y hCd (νfam y)
      (fun t => (Y.law y).withDensity (populationDensity Y ρ y t))
      (fun _ => withDensity_absolutelyContinuous _ _) hCons hνlaw
  obtain ⟨hUmeas, hUlaw⟩ := hU x hx
  -- The one remaining step: the path-space CBI realisation (Open child).
  obtain ⟨B, hBstate, hBorig, hBCBI⟩ :=
    Kyprianou.Ch10.Draft.pathspace_cbi_realisation Ω m Y T ρ νfam U I u
    hB hM hCd hIdent hk hρ hn hUmeas
    (fun y hy => ⟨(hνfam y hy).1, (hU y hy).2⟩) hIphi hu
  refine ⟨νfam x, U, I, B, u, (hνfam x hx).1, hUmeas, hUlaw, hBstate,
    hBorig x hx, hIphi, ?_, hBCBI⟩
  intro θ hθ
  rw [hIphi θ]
  exact size_biased_immigration_equals_derivative_gap T ρ hρ θ hθ
