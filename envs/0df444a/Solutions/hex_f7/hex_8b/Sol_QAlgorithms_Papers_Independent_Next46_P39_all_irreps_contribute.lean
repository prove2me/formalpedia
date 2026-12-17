-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P39.all_irreps_contribute
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T11:38:56.506958+00:00
-- url     : https://prove2.me/submissions/548bfa50-1f28-4600-bb70-49d1971d9e93
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ab.hex_5b.Thm_QAlgorithms_Papers_Independent_Next46_P39_orbit_span_dimension
import Theorems.hex_2e.hex_2b.Thm_QAlgorithms_Papers_Independent_Next46_P39_likelihood_dimension
import Definitions.hex_fc.hex_a1.Def_QAlgorithms_Papers_Independent_Next46_P39
noncomputable section

open QAlgorithms.Papers.Independent.Next46.P39

open MeasureTheory

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator Manifold ContDiff

open QAlgorithms.Measurements (DensityPOVM)

open QAlgorithms.Papers.Independent.Information100.P56 (entropy)

attribute [local instance] Classical.propDecidable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixMeasurable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixBorel

variable {G I S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype S] [DecidableEq S] [Nonempty S]

variable (R : FiniteModel G I S)

variable {R}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G]


theorem solution (_finite : FiniteDimensional ℝ E) (_lie : LieGroup 𝓘(ℝ, E) ∞ G)
    (R : FiniteModel G I S) (D : SchmidtInput R) (hD : D.OptimalShape) :
    (∀ s, D.c s ≠ 0 ∧ D.r s = min (R.d s) (R.m s) ∧
      Complex.normSq (D.c s) =
        ((R.d s * min (R.d s) (R.m s) : ℕ) : ℝ) / (ceilingLikelihood R : ℝ)) ∧
    orbitDimension (R := R) D.vector = ceilingLikelihood R ∧
    (∃ Xi, IsSeed R Xi ∧ likelihood Xi (QAlgorithms.pureDensity D.vector) =
      ∑ s, (R.d s * min (R.d s) (R.m s) : ℕ)) := by
  have eq : orbitDimension (R := R) D.vector = ceilingLikelihood R := by
    rw [(orbit_span_dimension _finite _lie R D).2,ceilingLikelihood]
    exact Finset.sum_congr rfl fun s _ => by rw [hD.1 s]
  have hb : D.Balanced := by
    constructor
    · intro s
      rw [eq,hD.1 s]
      exact hD.2.2 s
    · intro s t
      exact (hD.2.1 s t).trans (by rw [hD.1 s,Nat.cast_min])
  refine ⟨fun s => ⟨fun h => ?_,hD.1 s,hD.2.2 s⟩,eq,?_⟩
  · have hz := (D.absent s).mpr h
    rw [hD.1 s] at hz
    exact (lt_min (R.d_pos s) (R.m_pos s)).ne' hz
  · obtain ⟨Xi,hXi,he⟩ := (likelihood_dimension _finite _lie R D).2.mpr hb
    exact ⟨Xi,hXi,by rw [he,eq,ceilingLikelihood]⟩
