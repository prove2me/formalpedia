-- Prove2me | solution 1 for Nikodym.Scaffold.isNikodym_univ_sdiff_ptSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:20:07.706137+00:00
-- url     : https://prove2.me/submissions/24f54581-0adc-4769-88de-bbe57f45c4dd

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_a2.hex_0d.Thm_Nikodym_Scaffold_tangent_hypothesis
import Theorems.hex_6b.hex_ba.Thm_Nikodym_isNikodym_univ_sdiff_piFinset


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ} [DecidableEq F]
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hk : 1 ≤ k)
    (hn : Fintype.card ι = n) (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q)
    (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) (hγ : γ = 1 / 10) {s : ℤ} {A : Finset R}
    (hA : A ⊆ S.boxFinset (γ * Params.M n q)) (hAs : ∀ a ∈ A, trace σ a = s)
    {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ)
    (hBc : ∀ w ∈ B, ∀ w' ∈ B, color σ n q k w = color σ n q k w') :
    IsNikodym (Finset.univ \ ptSet φ n q k A B) := by
  -- P01 is stated with the classical decidability instance; `convert` reconciles the instances
  have := isNikodym_univ_sdiff_piFinset (by omega) (ptFamily φ n q k A B)
    (S.tangent_hypothesis hn hn1 hqF hq1 hρ hγ hA hAs hB hBc)
  unfold ptSet
  convert this using 3
end Nikodym.Scaffold
