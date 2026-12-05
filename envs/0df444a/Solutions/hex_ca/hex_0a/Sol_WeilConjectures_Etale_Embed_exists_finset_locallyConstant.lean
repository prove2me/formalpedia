-- Prove2me | solution 1 for WeilConjectures.Etale.Embed.exists_finset_locallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:49.212636+00:00
-- url     : https://prove2.me/submissions/7cb9e6c6-b653-4f89-9961-a16ae732e870

import Mathlib
import Definitions.hex_1b.hex_8d.Def_WeilConjectures_Etale_IdempotentsSmoothBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Embed.exists_finset_locallyConstant`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct

namespace WeilConjectures.Etale.Embed

section Idem

variable {A C K : Type*} [CommRing A] [CommRing C] [CommRing K] [Algebra A C] [Algebra A K]

variable [Algebra.Smooth A C]

/-- A locally constant function on the spectrum of a base change descends to a finitely generated integral subalgebra -/
theorem _root_.solution {M : Type*} [AddCommGroup M]
    (F : LocallyConstant (PrimeSpectrum (C ⊗[A] K)) M) :
    ∃ S : Finset K, (∀ s ∈ S, IsIntegral A s) ∧ ∀ B : Subalgebra A K, (↑S : Set K) ⊆ B →
      ∃ F' : LocallyConstant (PrimeSpectrum (C ⊗[A] B)) M,
        F'.comap ⟨PrimeSpectrum.comap (mapSub A C K B).toRingHom,
          PrimeSpectrum.continuous_comap _⟩ = F := by
  classical
  have hfin := F.range_finite
  have hcl : ∀ m ∈ Set.range F, ∃ e : C ⊗[A] K, IsIdempotentElem e ∧
      (PrimeSpectrum.basicOpen e : Set _) = F ⁻¹' {m} := by
    intro m _
    obtain ⟨e, he, hs⟩ := PrimeSpectrum.isClopen_iff.1 (F.isLocallyConstant.isClopen_fiber m)
    exact ⟨e, he, hs.symm⟩
  choose e he hs using hcl
  have hS : ∀ m (hm : m ∈ Set.range F), ∃ S : Finset K, (∀ s ∈ S, IsIntegral A s) ∧
      ∀ B : Subalgebra A K, (↑S : Set K) ⊆ B →
        ∃ t : C ⊗[A] B, IsIdempotentElem t ∧ mapSub A C K B t = e m hm :=
    fun m hm ↦ exists_finset_idempotent (he m hm)
  choose S hSi hSB using hS
  let T : Finset K := hfin.toFinset.attach.biUnion fun m ↦
    S m.1 ((Set.Finite.mem_toFinset hfin).1 m.2)
  refine ⟨T, fun s hs ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.1 hs
    exact hSi _ _ s hm
  · apply exists_locallyConstant_comap
    intro m hm
    have hmT : m ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).2 hm
    obtain ⟨t, ht, hte⟩ := hSB m hm B (fun x hx ↦ hB (by
      simp only [T, Finset.coe_biUnion, Set.mem_iUnion]
      exact ⟨⟨m, hmT⟩, Finset.mem_attach _ _, hx⟩))
    refine ⟨t, ht, ?_⟩
    change ((PrimeSpectrum.basicOpen (mapSub A C K B t) : TopologicalSpace.Opens _) :
      Set (PrimeSpectrum (C ⊗[A] K))) = _
    rw [hte, hs]

end Idem

end WeilConjectures.Etale.Embed

end
