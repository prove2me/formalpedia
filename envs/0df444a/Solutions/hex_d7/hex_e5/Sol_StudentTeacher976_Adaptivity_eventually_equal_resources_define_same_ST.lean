-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.eventually_equal_resources_define_same_ST
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:08:17.676145+00:00
-- url     : https://prove2.me/submissions/e60fcf2c-2705-433e-8c25-fe9a496a4e7d

import Theorems.hex_92.hex_b4.Thm_StudentTeacher976_Adaptivity_eventual_resource_embedding

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FiniteResourceVariation

private theorem inclusion (i : ℕ) (r₁ q₁ r₂ q₂ : ℕ → ℕ)
    (hr₁ : PolyTimeLength r₁) (hq₁ : PolyTimeLength q₁)
    (hr₂ : PolyTimeLength r₂) (hq₂ : PolyTimeLength q₂)
    (hrpos : ∀ n,1 ≤ resource r₂ n) (hqpos : ∀ n,1 ≤ resource q₂ n)
    (N : ℕ)
    (hdom : ∀ n,N ≤ n → resource r₁ n ≤ resource r₂ n ∧ resource q₁ n ≤ resource q₂ n) :
    ST i r₁ q₁ ⊆ ST i r₂ q₂ := by
  rintro R ⟨P,f,hf,hshape,hwin⟩
  obtain ⟨g,hg,hgs,hgw⟩ := eventual_resource_embedding i P r₁ q₁ r₂ q₂
    hr₁ hq₁ hr₂ hq₂ hrpos hqpos N hdom f hf hshape hwin
  exact ⟨P,g,hg,hgs,hgw⟩

theorem equality (i : ℕ) (r₁ q₁ r₂ q₂ : ℕ → ℕ)
    (hr₁ : PolyTimeLength r₁) (hq₁ : PolyTimeLength q₁)
    (hr₂ : PolyTimeLength r₂) (hq₂ : PolyTimeLength q₂)
    (hrpos₁ : ∀ n,1 ≤ resource r₁ n) (hqpos₁ : ∀ n,1 ≤ resource q₁ n)
    (hrpos₂ : ∀ n,1 ≤ resource r₂ n) (hqpos₂ : ∀ n,1 ≤ resource q₂ n)
    (N : ℕ)
    (heq : ∀ n,N ≤ n → resource r₁ n = resource r₂ n ∧ resource q₁ n = resource q₂ n) :
    ST i r₁ q₁ = ST i r₂ q₂ := by
  apply Set.Subset.antisymm
  · apply inclusion i r₁ q₁ r₂ q₂ hr₁ hq₁ hr₂ hq₂ hrpos₂ hqpos₂ N
    intro n hn
    exact ⟨(heq n hn).1.le,(heq n hn).2.le⟩
  · apply inclusion i r₂ q₂ r₁ q₁ hr₂ hq₂ hr₁ hq₁ hrpos₁ hqpos₁ N
    intro n hn
    exact ⟨(heq n hn).1.symm.le,(heq n hn).2.symm.le⟩
end StudentTeacher976.Adaptivity.FiniteResourceVariation
end

section
open StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (r₁ q₁ r₂ q₂ : ℕ → ℕ)
    (hr₁ : PolyTimeLength r₁) (hq₁ : PolyTimeLength q₁)
    (hr₂ : PolyTimeLength r₂) (hq₂ : PolyTimeLength q₂)
    (hrpos₁ : ∀ n,1 ≤ resource r₁ n) (hqpos₁ : ∀ n,1 ≤ resource q₁ n)
    (hrpos₂ : ∀ n,1 ≤ resource r₂ n) (hqpos₂ : ∀ n,1 ≤ resource q₂ n)
    (N : ℕ)
    (heq : ∀ n,N ≤ n → resource r₁ n = resource r₂ n ∧ resource q₁ n = resource q₂ n) :
    ST i r₁ q₁ = ST i r₂ q₂ := FiniteResourceVariation.equality i r₁ q₁ r₂ q₂ hr₁ hq₁ hr₂ hq₂ hrpos₁ hqpos₁ hrpos₂ hqpos₂ N heq
end
