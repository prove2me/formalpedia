-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.KummerRows.kernelRow_exact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:33.456157+00:00
-- url     : https://prove2.me/submissions/b44470a3-f725-47a7-9ec6-d379408417dc

import Mathlib
import Definitions.hex_4f.hex_c6.Def_WeilConjectures_PoincareDuality_CurveDualityKummerRows

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.KummerRows.kernelRow_exact`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.KummerRows.fromLeft WeilConjectures.PoincareDuality.KummerRows.leftRow WeilConjectures.PoincareDuality.KummerRows.scalar_naturality from Definitions.hex_4f.hex_c6.Def_WeilConjectures_PoincareDuality_CurveDualityKummerRows

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace WeilConjectures.PoincareDuality.KummerRows
open private fromLeft leftRow scalar_naturality from Definitions.hex_4f.hex_c6.Def_WeilConjectures_PoincareDuality_CurveDualityKummerRows

variable {C : Type*} [Category* C] [Abelian C]

variable (S : ShortComplex C) (n : ℕ)

private theorem leftRow_exact (hS : S.ShortExact) : (leftRow S n).Exact := by
  letI := hS.mono_f
  haveI : Mono (fromLeft S n) := mono_of_mono_fac
    (pullback.lift_fst S.f 0 (by rw [S.zero, zero_comp]))
  haveI : Mono (leftRow S n).f := inferInstanceAs (Mono (fromLeft S n))
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ ?_)
  intro A k hk
  change k ≫ pullback.snd S.g (scalar n S.X₃) = 0 at hk
  have h : (k ≫ pullback.fst S.g (scalar n S.X₃)) ≫ S.g = 0 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hk, zero_comp]
  let l := KernelFork.IsLimit.lift' hS.fIsKernel _ h
  refine ⟨l.val, pullback.hom_ext ?_ ?_⟩
  · simp only [fromLeft, Category.assoc, pullback.lift_fst]
    exact l.property
  · simp only [fromLeft, Category.assoc, pullback.lift_snd, comp_zero, hk]

theorem epi_toW (hS : S.ShortExact) [Epi (scalar n S.X₁)] : Epi (toW S n) := by
  letI := hS.epi_g
  let m : S ⟶ leftRow S n :=
    { τ₁ := scalar n S.X₁
      τ₂ := toW S n
      τ₃ := 𝟙 _
      comm₁₂ := by
        apply pullback.hom_ext
        · simp only [fromLeft, leftRow, Category.assoc, pullback.lift_fst, toW_fst]
          exact scalar_naturality n S.f
        · simp only [fromLeft, leftRow, Category.assoc, pullback.lift_snd, comp_zero, toW_snd, S.zero]
      comm₂₃ := by simp [leftRow] }
  haveI : Epi (leftRow S n).g :=
    inferInstanceAs (Epi (pullback.snd S.g (scalar n S.X₃)))
  haveI : Epi m.τ₁ := inferInstanceAs (Epi (scalar n S.X₁))
  haveI : Epi m.τ₃ := inferInstanceAs (Epi (𝟙 S.X₃))
  exact ShortComplex.epi_τ₂_of_exact_of_epi m (leftRow_exact S n hS)

variable {M : C} (a : M ⟶ S.X₁) (ha : a ≫ scalar n S.X₁ = 0)

/-- The kernel row is short exact -/
theorem _root_.solution (hS : S.ShortExact)
    (hM : (ShortComplex.mk a (scalar n S.X₁) ha).ShortExact) :
    (kernelRow S n a ha).ShortExact := by
  letI := hS.mono_f
  letI := hM.mono_f
  letI := hM.epi_g
  letI : Epi (toW S n) := epi_toW S n hS
  haveI : Mono (kernelRow S n a ha).f := inferInstanceAs (Mono (a ≫ S.f))
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstanceAs (Epi (toW S n)) }
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ ?_)
  intro A k hk
  change k ≫ toW S n = 0 at hk
  have h₁ : k ≫ S.g = 0 := by
    rw [← toW_snd S n, ← Category.assoc, hk, zero_comp]
  have h₂ : k ≫ scalar n S.X₂ = 0 := by
    rw [← toW_fst S n, ← Category.assoc, hk, zero_comp]
  let l := KernelFork.IsLimit.lift' hS.fIsKernel k h₁
  have hl : l.val ≫ S.f = k := l.property
  have h₃ : l.val ≫ scalar n S.X₁ = 0 := by
    rw [← cancel_mono S.f, Category.assoc, scalar_naturality n S.f,
      ← Category.assoc, hl, h₂, zero_comp]
  let m := KernelFork.IsLimit.lift' hM.fIsKernel l.val h₃
  have hm : m.val ≫ a = l.val := m.property
  exact ⟨m.val, by rw [← Category.assoc, hm, hl]⟩

end WeilConjectures.PoincareDuality.KummerRows
end

end
