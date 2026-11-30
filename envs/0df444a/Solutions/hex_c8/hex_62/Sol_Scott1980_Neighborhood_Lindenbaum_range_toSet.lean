-- Prove2me | solution 1 for Scott1980.Neighborhood.Lindenbaum.range_toSet
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:18:58.980253+00:00
-- url     : https://prove2.me/submissions/56d405ad-2459-4ad6-be9d-676c49935783

import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem solution : Set.range Lindenbaum.toSet = {X | GeneratedBy generator X} := by
  have hformula : ∀ φ : Formula, GeneratedBy generator (evalSet φ) := by
    intro φ
    induction φ with
    | var i => exact GeneratedBy.of i
    | bot =>
      rw [evalSet, ← Set.compl_univ]
      exact GeneratedBy.compl GeneratedBy.univ
    | top => exact GeneratedBy.univ
    | neg _ ih => exact GeneratedBy.compl ih
    | and _ _ ihφ ihψ => exact GeneratedBy.inter ihφ ihψ
    | or _ _ ihφ ihψ => exact GeneratedBy.union ihφ ihψ
  ext X
  constructor
  · rintro ⟨x, rfl⟩
    exact Quotient.inductionOn x hformula
  · intro hX
    induction hX with
    | of i => exact ⟨Quotient.mk _ (.var i), rfl⟩
    | univ => exact ⟨Quotient.mk _ .top, rfl⟩
    | inter _ _ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁
      obtain ⟨x₂, hx₂⟩ := ih₂
      obtain ⟨φ, rfl⟩ := Quotient.exists_rep x₁
      obtain ⟨ψ, rfl⟩ := Quotient.exists_rep x₂
      refine ⟨Quotient.mk _ (.and φ ψ), ?_⟩
      change evalSet φ ∩ evalSet ψ = _
      exact congrArg₂ (· ∩ ·) hx₁ hx₂
    | union _ _ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁
      obtain ⟨x₂, hx₂⟩ := ih₂
      obtain ⟨φ, rfl⟩ := Quotient.exists_rep x₁
      obtain ⟨ψ, rfl⟩ := Quotient.exists_rep x₂
      refine ⟨Quotient.mk _ (.or φ ψ), ?_⟩
      change evalSet φ ∪ evalSet ψ = _
      exact congrArg₂ (· ∪ ·) hx₁ hx₂
    | compl _ ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨φ, rfl⟩ := Quotient.exists_rep x
      refine ⟨Quotient.mk _ (.neg φ), ?_⟩
      change (evalSet φ)ᶜ = _
      exact congrArg (·ᶜ) hx
