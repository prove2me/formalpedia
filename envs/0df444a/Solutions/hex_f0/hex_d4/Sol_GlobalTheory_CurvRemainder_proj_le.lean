-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.proj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:15:07.448592+00:00
-- url     : https://prove2.me/submissions/4a5902db-65db-404e-bf94-18fe356beba1

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
import Theorems.hex_d9.hex_98.Thm_GlobalTheory_CurvRemainder_re_form_comb_nonneg
import Theorems.hex_b8.hex_a6.Thm_GlobalTheory_CurvRemainder_proj_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]
namespace GlobalTheory.CurvRemainder
theorem _root_.solution {P₀ P : Matrix n n ℂ} (h₀ : P₀.PosSemidef) (h₁ : P.PosSemidef) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {X p q : n → ℂ}
    (h : ∀ w, form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X w
      = ((1 - σ : ℝ) : ℂ) * form P₀ p w + (σ : ℂ) * form P q w) (u : n → ℂ) :
    (1 - σ) * (form P₀ p p).re + σ * (form P q q).re
        - (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X X).re
      ≤ (1 - σ) * (form P₀ (p - u) (p - u)).re + σ * (form P (q - u) (q - u)).re := by
  rw [proj_eq h₀.isHermitian h₁.isHermitian h u]
  linarith [re_form_comb_nonneg h₀ h₁ hσ0 hσ1 (X - u)]
end GlobalTheory.CurvRemainder
