-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel.span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:00:20.68458+00:00
-- url     : https://prove2.me/submissions/a80ae7b8-891d-433e-a50b-7aada1cdf55e

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel
theorem _root_.solution {y : (Σ k, ι k) → Ω} [Module.Finite ℚ Ω] (a : K → ℤ) (τ : ℕ) :
    Submodule.span ℚ (chartLatNm y a τ : Set Ω) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro s _
  have halg : ∀ x : Ω, IsAlgebraic ℤ x := fun x =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).2 (IsAlgebraic.of_finite ℚ x)
  have hex : ∀ c : ∀ k, ι k, ∃ n : ℤ, n ≠ 0 ∧
      IsIntegral ℤ (n • (s * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * a k)))) := fun c =>
    (halg _).exists_integral_multiple
  choose n hn0 hn using hex
  have hN : (∏ c, n c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => hn0 c
  have hmem : (∏ c, n c) • s ∈ chartLatNm y a τ := by
    intro c _
    have e : ((∏ c, n c) • s) * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * a k)) =
        (∏ c' ∈ Finset.univ.erase c, n c') • (n c • (s * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * a k)))) := by
      rw [smul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ c), smul_mul_assoc]
    rw [e]
    exact ((hn c).zsmul _).tower_top
  have h1 : (∏ c, n c) • s ∈ Submodule.span ℚ (chartLatNm y a τ : Set Ω) := Submodule.subset_span hmem
  have h2 := Submodule.smul_mem _ (((∏ c, n c : ℤ) : ℚ)⁻¹) h1
  rwa [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hN), one_smul] at h2
end GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel
