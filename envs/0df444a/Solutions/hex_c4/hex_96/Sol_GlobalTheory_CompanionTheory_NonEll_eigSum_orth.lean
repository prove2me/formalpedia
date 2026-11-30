-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NonEll.eigSum_orth
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:19:15.202712+00:00
-- url     : https://prove2.me/submissions/4d0958d2-8cdd-40b8-a9ee-59e1344d74d4

import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Mathlib
import Mathlib.Tactic
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
set_option maxHeartbeats 1000000

section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll

theorem aux_nval {n : ℕ} (D : GL (Fin n) ℂ) : (nrmC D).val = D.val * ((D⁻¹ : GL (Fin n) ℂ).val)ᴴ := rfl

theorem aux_inv {n : ℕ} (D : GL (Fin n) ℂ) (x y : Fin n → ℂ) :
    formB D ((nrmC D).val *ᵥ x) ((nrmC D).val *ᵥ y) = formB D x y := by
  unfold formB
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have key : (nrmC D).valᴴ * ((D⁻¹ : GL (Fin n) ℂ).val * (nrmC D).val) = (D⁻¹ : GL (Fin n) ℂ).val := by
    rw [aux_nval, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc (D⁻¹ : GL (Fin n) ℂ).val D.val, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [Matrix.mul_assoc, key]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}
theorem _root_.solution (D : GL (Fin n) ℂ) {P Q : ℂ → Prop} (h : ∀ μ ν, P μ → Q ν → conj μ * ν ≠ 1)
    {x y : Fin n → ℂ} (hx : x ∈ eigSum D P) (hy : y ∈ eigSum D Q) : formB D x y = 0  := by
  have base : ∀ μ ν : ℂ, P μ → Q ν → ∀ a ∈ (endN D).eigenspace μ, ∀ b ∈ (endN D).eigenspace ν, formB D a b = 0 := by
    intro μ ν hμ hν a ha b hb
    rw [Module.End.mem_eigenspace_iff] at ha hb
    have ha' : (nrmC D).val *ᵥ a = μ • a := by rw [← Matrix.toLin'_apply]; exact ha
    have hb' : (nrmC D).val *ᵥ b = ν • b := by rw [← Matrix.toLin'_apply]; exact hb
    have h1 := aux_inv D a b
    rw [ha', hb'] at h1
    have h2 : formB D (μ • a) (ν • b) = conj μ * ν * formB D a b := by
      unfold formB
      rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      rfl
    rw [h2] at h1
    have h3 : (conj μ * ν - 1) * formB D a b = 0 := by rw [sub_mul, one_mul, h1, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (h μ ν hμ hν))
  have addl : ∀ a a' b : Fin n → ℂ, formB D (a + a') b = formB D a b + formB D a' b := by
    intro a a' b; unfold formB; rw [star_add, add_dotProduct]
  have addr : ∀ a b b' : Fin n → ℂ, formB D a (b + b') = formB D a b + formB D a b' := by
    intro a b b'; unfold formB; rw [Matrix.mulVec_add, dotProduct_add]
  have z1 : ∀ b : Fin n → ℂ, formB D 0 b = 0 := by intro b; unfold formB; rw [star_zero, zero_dotProduct]
  have z2 : ∀ a : Fin n → ℂ, formB D a 0 = 0 := by intro a; unfold formB; rw [Matrix.mulVec_zero, dotProduct_zero]
  have step : ∀ μ : ℂ, P μ → ∀ a ∈ (endN D).eigenspace μ, formB D a y = 0 := by
    intro μ hμ a ha
    unfold eigSum at hy
    induction hy using Submodule.iSup_induction' with
    | mem ν b hb => exact base μ ν.1 hμ ν.2 a ha b hb
    | zero => exact z2 a
    | add b b' _ _ ih ih' => rw [addr, ih, ih', add_zero]
  unfold eigSum at hx
  induction hx using Submodule.iSup_induction' with
  | mem μ a ha => exact step μ.1 μ.2 a ha
  | zero => exact z1 y
  | add a a' _ _ ih ih' => rw [addl, ih, ih', add_zero]

