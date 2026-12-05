-- Prove2me | solution 1 for WeilConjectures.Etale.B7.IsAIC.exists_pairSection
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:41.285362+00:00
-- url     : https://prove2.me/submissions/6fb2ef53-d73d-4d3d-8e59-7b42005a3331

import Mathlib
import Definitions.hex_23.hex_9b.Def_WeilConjectures_Etale_AbsolutelyIntegrallyClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.IsAIC.exists_pairSection`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.B7

universe u

/-- Standard étale algebras over an absolutely integrally closed ring have local sections -/
theorem _root_.solution {S : Type u} [CommRing S] (h : IsAIC S)
    (P : StandardEtalePair S) (𝔭 : Ideal P.Ring) [𝔭.IsPrime] :
    ∃ u : S, algebraMap S P.Ring u ∉ 𝔭 ∧ ∃ σ : P.Ring →+* Localization.Away u,
      σ.comp (algebraMap S P.Ring) = algebraMap S (Localization.Away u) := by
  let ρ : S →+* P.Ring ⧸ 𝔭 := (Ideal.Quotient.mk 𝔭).comp (algebraMap S P.Ring)
  have hx : P.f.eval₂ ρ (Ideal.Quotient.mk 𝔭 P.X) = 0 := by
    rw [show ρ = (Ideal.Quotient.mk 𝔭).comp (algebraMap S P.Ring) from rfl, ← hom_eval₂,
      ProLim.eval₂_X_f, map_zero]
  obtain ⟨a, ha, hax⟩ := h.exists_root_lift ρ _ P.f rfl P.monic_f hx
  refine ⟨P.g.eval a, ?_, ?_⟩
  · intro hmem
    have hu := ProLim.isUnit_eval₂_X_g P
    have h1 : Ideal.Quotient.mk 𝔭 (eval₂ (algebraMap S P.Ring) P.X P.g) = 0 := by
      rw [Polynomial.hom_eval₂, ← hax]
      change eval₂ ρ (ρ a) P.g = 0
      rw [eval₂_at_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _
      (Ideal.Quotient.eq_zero_iff_mem.1 h1) hu)
  · refine ⟨ProLim.pairLift P (algebraMap S (Localization.Away (P.g.eval a)))
      (algebraMap S _ a) ?_ ?_, ProLim.pairLift_comp P _ _ _ _⟩
    · rw [eval₂_at_apply, ha.eq_zero, map_zero]
    · rw [eval₂_at_apply]
      exact IsLocalization.Away.algebraMap_isUnit _

end WeilConjectures.Etale.B7
end

end
