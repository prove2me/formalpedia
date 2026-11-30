-- Prove2me | solution 1 for GlobalTheory.FlatFibre.flat_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:45:14.708181+00:00
-- url     : https://prove2.me/submissions/023bc5c3-c743-40f3-85c7-1690d50e695e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive
import Theorems.hex_35.hex_25.Thm_GlobalTheory_FlatFibre_dflat_vert
import Theorems.hex_30.hex_7f.Thm_GlobalTheory_FlatFibre_riem_flatOf
import Theorems.hex_63.hex_f5.Thm_GlobalTheory_FlatFibre_herm_self_re_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatFibre
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FlatFibre
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} :
    IsPeriodMap B τ →
      (∀ P ∈ cov B g, ∀ v w : Fin g → ℂ, om0 τ P ![(0, v), (0, w)] = -(herm (τ P.1) v w).im) ∧
      (∀ P ∈ cov B g, ∀ v : Fin g → ℂ, v ≠ 0 → 0 < om0 τ P ![(0, v), (0, Complex.I • v)]) := by
  intro hτ
  have key : ∀ P ∈ cov B g, ∀ v w : Fin g → ℂ,
      om0 τ P ![(0, v), (0, w)] = -(herm (τ P.1) v w).im := by
    intro P hP v w
    have h0 : om0 τ P ![(0, v), (0, w)] = riem (dflat τ P (0, v)) (dflat τ P (0, w)) := rfl
    rw [h0, dflat_vert hτ hP, dflat_vert hτ hP]
    exact riem_flatOf _ (hτ.2.2 P.1 hP.1).1 v w
  refine ⟨key, fun P hP v hv => ?_⟩
  rw [key P hP]
  have : herm (τ P.1) v (Complex.I • v) = -Complex.I * herm (τ P.1) v v := by
    simp only [herm, star_smul, dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_I]
  rw [this]
  have hpos := herm_self_re_pos (τ P.1) (hτ.2.2 P.1 hP.1).2 hv
  simpa [Complex.mul_im] using hpos
end GlobalTheory.FlatFibre
