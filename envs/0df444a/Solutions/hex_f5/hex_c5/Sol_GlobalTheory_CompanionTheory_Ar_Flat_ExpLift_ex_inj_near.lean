-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.ex_inj_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:08:48.002478+00:00
-- url     : https://prove2.me/submissions/ec5250e6-0bcb-4b94-8723-5520e85d6949

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Theorems.hex_d8.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_box_of_eventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {g n : ℕ}
  {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
theorem _root_.solution (e : FamExp G M B ψ) {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ b₀ ∈ W ∧ ∃ r : ℝ, 0 < r ∧ ∀ b ∈ W, ∀ w ∈ ball (0 : Fin g → ℂ) r,
      ∀ w' ∈ ball (0 : Fin g → ℂ) r, e.ex b w = e.ex b w' → w = w' := by
  obtain ⟨V, N, f, L, -, -, hL, -⟩ := e.log b₀ hb₀
  obtain ⟨W, hW, hb₀W, r, hr, hWr⟩ := box_of_eventually hL
  refine ⟨W, hW, hb₀W, r, hr, fun b hb w hw w' hw' hww' => ?_⟩
  have h1 : L (b, fun j => valAt' (e.ex b w).left V (f j)) = w := hWr b hb w hw
  have h2 : L (b, fun j => valAt' (e.ex b w').left V (f j)) = w' := hWr b hb w' hw'
  rw [← h1, ← h2, hww']
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
