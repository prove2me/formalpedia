-- Prove2me | solution 1 for KStar.Ram.IsImagQuad.primitiveCharacter_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:44:53.29133+00:00
-- url     : https://prove2.me/submissions/0b404177-3497-40a6-bc49-0e0cb015faa6

import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_f3.hex_02.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_QuadraticCharacterLegendreSymbol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
private lemma quad_gen {d : ℕ} [Fact d.Prime] {g : (ZMod d)ˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    {χ : MulChar (ZMod d) ℂ} (h2 : χ ^ 2 = 1) (h1 : χ ≠ 1) : χ g = -1 := by
  have hs : χ g ^ 2 = 1 := by
    rw [← MulChar.pow_apply_coe, h2, MulChar.one_apply_coe]
  rcases sq_eq_one_iff.mp hs with h | h
  · exact absurd ((MulChar.eq_iff hg χ 1).mpr (by rw [h, MulChar.one_apply_coe])) h1
  · exact h
private lemma quadC_sq (d : ℕ) [Fact d.Prime] : quadC d ^ 2 = 1 := by
  ext a
  rw [MulChar.pow_apply_coe, quadC, MulChar.ringHomComp_apply, ← map_pow,
    quadraticChar_sq_one a.ne_zero, map_one, MulChar.one_apply_coe]
private lemma quadC_ne (d : ℕ) [Fact d.Prime] (h : d ≠ 2) : quadC d ≠ 1 := by
  rw [quadC, Ne, MulChar.ringHomComp_eq_one_iff (by exact Int.cast_injective)]
  exact quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact h)
private lemma quad_unique {d : ℕ} [Fact d.Prime] {χ : DirichletCharacter ℂ d} (h2 : χ ^ 2 = 1)
    (h1 : χ ≠ 1) : χ = quadC d := by
  have hd : d ≠ 2 := by
    rintro rfl
    apply h1
    ext x
    rw [Subsingleton.elim x 1]
    simp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod d)ˣ)
  refine (MulChar.eq_iff hg _ _).mpr ?_
  rw [quad_gen hg h2 h1, quad_gen hg (quadC_sq d) (quadC_ne d hd)]
private lemma sub_smul_mul_sub_smul_eq_zero_of_quadratic {d c : ℕ} [Fact d.Prime] (hc : c = d) {χ : DirichletCharacter ℂ c}
    (h2 : χ ^ 2 = 1) (h1 : χ ≠ 1) (m : ℕ) : χ (m : ZMod c) = (legendreSym d m : ℂ) := by
  subst hc
  rw [quad_unique h2 h1]
  simp [quadC, legendreSym]
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
namespace KStar.Ram
namespace IsImagQuad
theorem _root_.solution {d : ℕ} [Fact d.Prime] {ψ : DirichletCharacter ℂ N}
    (h : IsImagQuad ψ d) (m : ℕ) :
    ψ.primitiveCharacter (m : ZMod ψ.conductor) = (legendreSym d m : ℂ) := by
  obtain ⟨h2, hodd, hc⟩ := h
  refine sub_smul_mul_sub_smul_eq_zero_of_quadratic hc ?_ ?_ m
  · apply changeLevel_injective ψ.conductor_dvd_level
    rw [map_pow, changeLevel_primitiveCharacter, h2, map_one]
  · intro h1
    have := changeLevel_primitiveCharacter ψ
    rw [h1, map_one] at this
    have h3 : ψ.conductor = 1 := eq_one_iff_conductor_eq_one.mp this.symm
    exact (Fact.out : d.Prime).one_lt.ne' (hc ▸ h3)
end IsImagQuad
end KStar.Ram
