-- Prove2me | solution 2 for GlobalTheory.Poinc.OrbTrace.norm_prod_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:37:25.366809+00:00
-- url     : https://prove2.me/submissions/1aadeb7a-15da-4b83-aff8-0111d73db9c9

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_d8.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevel
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.OrbTrace
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem _root_.solution {ι : Type} (s : Finset ι) (a b : ι → K) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ ε) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ε := by
  classical
  have key : ∀ t : Finset ι, ‖∏ i ∈ t, b i‖ ≤ 1 ∧ ‖∏ i ∈ t, a i - ∏ i ∈ t, b i‖ ≤ ε := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [h0]
    | insert j t hj ih =>
      obtain ⟨hB, hD⟩ := ih
      have hbj : ‖b j‖ ≤ 1 := by
        have e1 : b j = a j + (b j - a j) := by ring
        rw [e1]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (ha j) (by rw [norm_sub_rev]; exact (hab j).trans h1))
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      refine ⟨by rw [norm_mul]; exact mul_le_one₀ hbj (norm_nonneg _) hB, ?_⟩
      have e : a j * ∏ i ∈ t, a i - b j * ∏ i ∈ t, b i =
          a j * (∏ i ∈ t, a i - ∏ i ∈ t, b i) + (a j - b j) * ∏ i ∈ t, b i := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc ‖a j‖ * ‖∏ i ∈ t, a i - ∏ i ∈ t, b i‖ ≤ 1 * ε := mul_le_mul (ha j) hD (norm_nonneg _) zero_le_one
          _ = ε := one_mul ε
      · rw [norm_mul]
        calc ‖a j - b j‖ * ‖∏ i ∈ t, b i‖ ≤ ε * 1 := mul_le_mul (hab j) hB (norm_nonneg _) h0
          _ = ε := mul_one ε
  exact (key s).2
