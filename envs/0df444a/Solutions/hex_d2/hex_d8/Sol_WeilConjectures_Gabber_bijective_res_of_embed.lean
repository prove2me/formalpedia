-- Prove2me | solution 1 for WeilConjectures.Gabber.bijective_res_of_embed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:37:20.689461+00:00
-- url     : https://prove2.me/submissions/e3af12b9-953d-4f1a-a59a-7e91a403db2b

import Mathlib
import Definitions.hex_57.hex_d0.Def_WeilConjectures_TraceFormula_ProjDegShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Gabber.bijective_res_of_embed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.Gabber

universe w w' u u' v v'

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ]
  (R : 𝒜 ⥤ ℬ) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {O : 𝒜} {O' : ℬ} (τ : O' ⟶ R.obj O)

variable (T : 𝒜 → Prop)

/-- Dimension shifting for restriction maps -/
theorem _root_.solution
    (hQ : ∀ {F F' : 𝒜} (m : F ⟶ F'), Mono m → T F → T F' → T (cokernel m))
    (hE : ∀ F, T F → ∃ (G : 𝒜) (m : F ⟶ G), Mono m ∧ T G ∧
      ∀ q, Function.Bijective (res R τ G q)) :
    ∀ (q : ℕ) (F : 𝒜), T F → Function.Bijective (res R τ F q) := by

  have hinj : ∀ (q : ℕ), (∀ p, p + 1 = q → ∀ F, T F → Function.Bijective (res R τ F p)) →
      ∀ F, T F → Function.Injective (res R τ F q) := by
    intro q ih F hF
    obtain ⟨G, m, hm, hG, hGb⟩ := hE F hF
    let S := sesOf m
    have hS : S.ShortExact := sesOf_shortExact m
    have hS' := hS.map_of_exact R
    have : Mono (R.map m) := hS'.mono_f
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have hξm : ξ.comp (Ext.mk₀ m) (add_zero q) = 0 := by
      apply (hGb q).1
      rw [res_comp_mk₀, hξ, Ext.zero_comp, map_zero]
    rcases q with _ | p
    · exact eq_zero_of_comp_mono_zero m ξ hξm
    · obtain ⟨η, rfl⟩ := Ext.covariant_sequence_exact₁ O hS ξ hξm rfl
      rw [show res R τ F (p + 1) (η.comp hS.extClass rfl) = _ from
        res_comp_extClass R τ hS p η] at hξ
      obtain ⟨θ, hθ⟩ := Ext.covariant_sequence_exact₃ O' hS' _ rfl hξ
      obtain ⟨θ', rfl⟩ := (hGb p).2 θ
      have e : res R τ S.X₃ p (θ'.comp (Ext.mk₀ S.g) (add_zero p)) = res R τ S.X₃ p η := by
        rw [res_comp_mk₀]
        exact hθ
      rw [← (ih p rfl S.X₃ (hQ m hm hF hG)).1 e, Ext.comp_assoc_of_second_deg_zero,
        hS.comp_extClass, Ext.comp_zero]

  have hsurj : ∀ (q : ℕ), (∀ p, p + 1 = q → ∀ F, T F → Function.Bijective (res R τ F p)) →
      (∀ F, T F → Function.Injective (res R τ F q)) →
      ∀ F, T F → Function.Surjective (res R τ F q) := by
    intro q ih hi F hF ζ
    obtain ⟨G, m, hm, hG, hGb⟩ := hE F hF
    let S := sesOf m
    have hS : S.ShortExact := sesOf_shortExact m
    have hS' := hS.map_of_exact R
    have : Mono (R.map m) := hS'.mono_f
    obtain ⟨γ, hγ⟩ := (hGb q).2 (ζ.comp (Ext.mk₀ (R.map m)) (add_zero q))
    have hγg : γ.comp (Ext.mk₀ S.g) (add_zero q) = 0 := by
      apply hi _ (hQ m hm hF hG)
      rw [res_comp_mk₀, hγ, map_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
        ← R.map_comp, S.zero, R.map_zero, Ext.mk₀_zero, Ext.comp_zero]
    obtain ⟨ξ₀, rfl⟩ := Ext.covariant_sequence_exact₂ O hS γ hγg
    have hd : (res R τ F q ξ₀ - ζ).comp (Ext.mk₀ (R.map m)) (add_zero q) = 0 := by
      rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, ← res_comp_mk₀, hγ, add_neg_cancel]
    rcases q with _ | p
    · exact ⟨ξ₀, sub_eq_zero.1 (eq_zero_of_comp_mono_zero (R.map m) _ hd)⟩
    · obtain ⟨η', hη'⟩ := Ext.covariant_sequence_exact₁ O' hS' _ hd rfl
      obtain ⟨η, rfl⟩ := (ih p rfl S.X₃ (hQ m hm hF hG)).2 η'
      refine ⟨ξ₀ - η.comp hS.extClass rfl, ?_⟩
      rw [map_sub, res_comp_extClass R τ hS p η]
      erw [hη']
      rw [sub_sub_cancel]
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have ih' : ∀ p, p + 1 = q → ∀ F, T F → Function.Bijective (res R τ F p) :=
      fun p hp ↦ ih p (by omega)
    exact fun F hF ↦ ⟨hinj q ih' F hF, hsurj q ih' (hinj q ih') F hF⟩

end WeilConjectures.Gabber
end

end
