-- Prove2me | solution 1 for hasDerivWithinAt_cayley
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:56.322476+00:00
-- url     : https://prove2.me/submissions/5e13708e-b862-4b72-ad98-b8e621a381cd

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_f8.hex_be.Thm_sub_mul_inverse
public import Theorems.hex_19.hex_23.Thm_commute_inverse
public import Theorems.hex_fb.hex_1b.Thm_star_inverse
public import Theorems.hex_40.hex_af.Thm_hasDerivWithinAt_inverse_one_sub

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
theorem _root_.solution {W A : ℝ → E →L[ℂ] E} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt W (I • (W t * A t)) s t) (hWu : W t ∈ unitary (E →L[ℂ] E))
    (hu : IsUnit (1 - W t)) :
    HasDerivWithinAt (fun τ => cayley (W τ))
      ((2 : ℂ) • (star (Ring.inverse (1 - W t)) * A t * Ring.inverse (1 - W t))) s t := by
  have hX := hasDerivWithinAt_inverse_one_sub h hu
  have h1 : HasDerivWithinAt (fun τ => 1 + W τ) (I • (W t * A t)) s t := by
    simpa using h.const_add 1
  have h2 := (h1.mul hX).const_smul I
  unfold cayley
  refine (fun {f d₁ d₂ s x} (e : d₁ = d₂) (h : HasDerivWithinAt f d₂ s x) =>
    (by subst e; exact h : HasDerivWithinAt f d₁ s x)) ?_ h2
  rw [star_inverse hWu hu]
  have hc := commute_inverse hu
  have h1' := sub_mul_inverse hu
  generalize Ring.inverse (1 - W t) = X at hc h1' ⊢
  generalize W t = w at hc h1' ⊢
  generalize A t = a
  have key : (w * a) * X + (1 + w) * (X * (w * a) * X) = (2 : ℂ) • (X * (w * a) * X) := by
    have e2' : (w * a) * X = (1 - w) * X * ((w * a) * X) := by rw [h1', one_mul]
    rw [two_smul]
    conv_lhs => rw [e2']
    noncomm_ring
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← smul_add, key,
    smul_smul, smul_smul, I_mul_I]
  simp only [mul_assoc, neg_mul]
  module
