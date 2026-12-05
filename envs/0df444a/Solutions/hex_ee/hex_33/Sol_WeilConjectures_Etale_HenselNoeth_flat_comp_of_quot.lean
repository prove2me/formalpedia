-- Prove2me | solution 1 for WeilConjectures.Etale.HenselNoeth.flat_comp_of_quot
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:34:06.352439+00:00
-- url     : https://prove2.me/submissions/a93d57eb-9205-40e5-85ef-c7c03158650b

import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Flat
import Definitions.hex_4d.hex_f4.Def_WeilConjectures_Etale_AdicCompletionFlat
import Definitions.hex_fe.hex_ea.Def_WeilConjectures_Etale_AdicCompletionFlatHeavy
import Theorems.hex_91.hex_3d.Thm_WeilConjectures_Etale_HenselNoeth_flat_of_quotients
import Theorems.hex_d7.hex_06.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_of_isAdicComplete_span

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselNoeth.flat_comp_of_quot`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.HenselNoeth

universe u

variable {S : Type u} [CommRing S] (J : Ideal S)

/-- Flatness into the completion from compatible quotients -/
theorem _root_.solution (hJ : J.FG) [IsNoetherianRing (S ⧸ J)] {B : Type u} [CommRing B]
    [IsNoetherianRing B] (ψ : B →+* S) (I : Ideal B) (hI : I.map ψ = J)
    (hs : ∀ (m : ℕ) (s : S), ∃ b : B, s - ψ b ∈ J ^ m)
    (hb : ∀ (m : ℕ) (b : B), ψ b ∈ J ^ m → b ∈ I ^ m) :
    ((algebraMap S (AdicCompletion J S)).comp ψ).Flat := by
  have := isNoetherianRing_adicCompletion J hJ
  set φ := (algebraMap S (AdicCompletion J S)).comp ψ
  have hmap : I.map (φ.comp (RingHom.id B)) = J.map (algebraMap S (AdicCompletion J S)) := by
    rw [RingHom.comp_id, ← Ideal.map_map, hI]
  have := flat_of_quotients (RingHom.id B) φ (RingHom.Flat.id B) I
    (hmap ▸ map_algebraMap_le_jacobson J hJ) (fun m t ↦ ?_) (fun m b hb' ↦ ?_)
  · rwa [RingHom.comp_id] at this
  · rw [hmap]
    obtain ⟨s, hs'⟩ := adic_exists_sub_mem J hJ m t
    obtain ⟨b, hb'⟩ := hs m s
    refine ⟨b, ?_⟩
    have h2 : algebraMap S (AdicCompletion J S) (s - ψ b) ∈
        J.map (algebraMap S (AdicCompletion J S)) ^ m := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hb'
    rw [map_sub] at h2
    have := add_mem hs' h2
    rwa [sub_add_sub_cancel] at this
  · rw [hmap] at hb'
    rw [Ideal.map_id]
    exact hb m b (mem_pow_of_algebraMap_adic J m _ hb')

end WeilConjectures.Etale.HenselNoeth
end

end
