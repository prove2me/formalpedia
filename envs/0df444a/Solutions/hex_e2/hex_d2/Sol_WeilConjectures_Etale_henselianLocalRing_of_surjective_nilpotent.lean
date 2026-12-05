-- Prove2me | solution 1 for WeilConjectures.Etale.henselianLocalRing_of_surjective_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:48.99408+00:00
-- url     : https://prove2.me/submissions/107c2bd7-38d0-410c-8b59-e06c0cf87b1b

import Mathlib
import Theorems.hex_2d.hex_41.Thm_WeilConjectures_Etale_isAdicComplete_of_pow_eq_bot

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.henselianLocalRing_of_surjective_nilpotent`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open Polynomial IsLocalRing WeilConjectures.Etale

namespace WeilConjectures.Etale

universe u

/-- A henselian pair over a local ring with nilpotent maximal ideal is henselian local -/
theorem _root_.solution {R T : Type*} [CommRing R] [CommRing T]
    (J : Ideal R) [HenselianRing R J] [IsLocalRing T] (f : R →+* T)
    (hf : Function.Surjective f) (hker : RingHom.ker f = J) (k : ℕ)
    (hk : maximalIdeal T ^ k = ⊥) : HenselianLocalRing R := by
  have hjac : J ≤ Ideal.jacobson ⊥ := HenselianRing.jac
  have hunit : ∀ x, IsUnit (f x) → IsUnit x := by
    intro x hx
    obtain ⟨v, hv⟩ := hx.exists_right_inv
    obtain ⟨y, rfl⟩ := hf v
    have hJ : x * y - 1 ∈ J := by
      rw [← hker, RingHom.mem_ker, map_sub, map_mul, map_one, hv, sub_self]
    have h1 := (Ideal.mem_jacobson_bot.1 (hjac hJ)) 1
    rw [mul_one, sub_add_cancel] at h1
    exact isUnit_of_mul_isUnit_left h1
  have : Nontrivial R := f.domain_nontrivial
  have hloc : IsLocalRing R := IsLocalRing.of_nonunits_add fun a b ha hb hab ↦ by
    have ha' : f a ∈ nonunits T := fun h ↦ ha (hunit a h)
    have hb' : f b ∈ nonunits T := fun h ↦ hb (hunit b h)
    exact IsLocalRing.nonunits_add ha' hb' (by rw [← map_add]; exact hab.map f)
  have hmem : ∀ x, x ∈ maximalIdeal R ↔ f x ∈ maximalIdeal T := fun x ↦ by
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    exact ⟨fun h h' ↦ h (hunit x h'), fun h h' ↦ h (h'.map f)⟩
  have : IsAdicComplete (maximalIdeal T) T := isAdicComplete_of_pow_eq_bot _ k hk
  refine { toIsLocalRing := hloc, is_henselian := fun g hg a₀ h₁ h₂ ↦ ?_ }

  obtain ⟨b, hbroot, hb⟩ := HenselianRing.is_henselian (R := T) (I := maximalIdeal T)
    (g.map f) (hg.map f) (f a₀) (by rw [eval_map_apply]; exact (hmem _).1 h₁)
    (by rw [derivative_map, eval_map_apply]; exact (h₂.map f).map _)
  obtain ⟨a₁, rfl⟩ := hf b
  have ha₁₀ : a₁ - a₀ ∈ maximalIdeal R := (hmem _).2 (by rw [map_sub]; exact hb)
  have hga₁ : g.eval a₁ ∈ J := by
    rw [← hker, RingHom.mem_ker, ← eval_map_apply]; exact hbroot
  have hd : IsUnit (g.derivative.eval a₁) := by
    by_contra hn
    have hn' : g.derivative.eval a₁ ∈ maximalIdeal R := (mem_maximalIdeal _).2 hn
    have hdiff : g.derivative.eval a₁ - g.derivative.eval a₀ ∈ maximalIdeal R := by
      obtain ⟨c, hc⟩ := sub_dvd_eval_sub a₁ a₀ g.derivative
      rw [hc]; exact Ideal.mul_mem_right _ _ ha₁₀
    have : g.derivative.eval a₀ ∈ maximalIdeal R := by
      have := Ideal.sub_mem _ hn' hdiff
      rwa [sub_sub_cancel] at this
    exact (mem_maximalIdeal _).1 this h₂
  obtain ⟨a, haroot, ha⟩ := HenselianRing.is_henselian (R := R) (I := J) g hg a₁ hga₁ (hd.map _)
  refine ⟨a, haroot, ?_⟩
  have : a - a₁ ∈ maximalIdeal R := by
    refine (hmem _).2 ?_
    have : f (a - a₁) = 0 := by rw [← RingHom.mem_ker, hker]; exact ha
    rw [this]; exact zero_mem _
  have := Ideal.add_mem _ this ha₁₀
  rwa [sub_add_sub_cancel] at this

end WeilConjectures.Etale
end

end
