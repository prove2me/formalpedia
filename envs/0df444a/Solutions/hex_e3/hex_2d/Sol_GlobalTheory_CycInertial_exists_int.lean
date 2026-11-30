-- Prove2me | solution 1 for GlobalTheory.CycInertial.exists_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:21:28.830715+00:00
-- url     : https://prove2.me/submissions/8874a9b4-e632-46af-811f-acef30d3041d

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen

set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.CycInertial
theorem _root_.solution (z : K) (r : Algebra.adjoin ℤ ({z} : Set K)) :
    ∃ (m : ℤ) (s : Algebra.adjoin ℤ ({z} : Set K)), r = m + (gen z - 1) * s := by
  obtain ⟨r, hr⟩ := r
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨1, 1, Subtype.ext (by simp)⟩
  | algebraMap m => exact ⟨m, 0, Subtype.ext (by simp)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨m₁, s₁, h₁⟩ := ihx
    obtain ⟨m₂, s₂, h₂⟩ := ihy
    refine ⟨m₁ + m₂, s₁ + s₂, Subtype.ext ?_⟩
    have e₁ := congrArg Subtype.val h₁
    have e₂ := congrArg Subtype.val h₂
    push_cast [coe_gen, Subtype.coe_mk] at e₁ e₂ ⊢
    rw [e₁, e₂]; ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨m₁, s₁, h₁⟩ := ihx
    obtain ⟨m₂, s₂, h₂⟩ := ihy
    refine ⟨m₁ * m₂, (m₁ : Algebra.adjoin ℤ ({z} : Set K)) * s₂ + s₁ * m₂ + (gen z - 1) * s₁ * s₂,
      Subtype.ext ?_⟩
    have e₁ := congrArg Subtype.val h₁
    have e₂ := congrArg Subtype.val h₂
    push_cast [coe_gen, Subtype.coe_mk] at e₁ e₂ ⊢
    rw [e₁, e₂]; ring
end GlobalTheory.CycInertial
