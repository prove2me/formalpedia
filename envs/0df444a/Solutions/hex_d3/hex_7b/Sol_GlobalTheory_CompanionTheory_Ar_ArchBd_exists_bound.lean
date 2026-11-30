-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ArchBd.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:55:41.498785+00:00
-- url     : https://prove2.me/submissions/4a0a0982-717c-4840-813e-b11b73a1fe82

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.ArchBd
theorem _root_.solution (f : MRing ι) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : (Σ k, ι k) → ℂ, (∀ p, ‖w p‖ ≤ 1) → ‖aeval w f‖ ≤ B := by
  induction f using MvPolynomial.induction_on with
  | C n => exact ⟨|(n : ℝ)|, abs_nonneg _, fun w _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨B₁, p₁, h₁⟩ := hf
    obtain ⟨B₂, p₂, h₂⟩ := hg
    refine ⟨B₁ + B₂, add_nonneg p₁ p₂, fun w hw => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (h₁ w hw) (h₂ w hw))
  | mul_X f p hf =>
    obtain ⟨B, p₀, h⟩ := hf
    refine ⟨B, p₀, fun w hw => ?_⟩
    rw [map_mul, aeval_X, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw p)).trans (h w hw)
end GlobalTheory.CompanionTheory.Ar.ArchBd
