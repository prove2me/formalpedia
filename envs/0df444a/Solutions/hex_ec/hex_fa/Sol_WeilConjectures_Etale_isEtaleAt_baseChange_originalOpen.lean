-- Prove2me | solution 1 for WeilConjectures.Etale.isEtaleAt_baseChange_originalOpen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:53:01.904786+00:00
-- url     : https://prove2.me/submissions/a7ef8af4-b50d-43b2-ac1f-f689a6a1a30d

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Theorems.hex_db.hex_b5.Thm_WeilConjectures_Etale_isEtaleAt_tensor_of_isEtaleAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isEtaleAt_baseChange_originalOpen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.Etale.Henselization
open WeilConjectures.Etale.FormalCoverTrivializations

namespace WeilConjectures.Etale

/-- Étaleness over $V'$ is preserved by base change to $A_3\langle t\rangle$ -/
theorem _root_.solution (A₂ A₃ : Type) [CommRing A₂] [CommRing A₃]
    [IsLocalRing A₃] [Algebra A₂ A₃] (V₂ : TopologicalSpace.Opens (PrimeSpectrum A₂))
    (V₃ : TopologicalSpace.Opens (PrimeSpectrum A₃))
    (hV₃ : ∀ p : PrimeSpectrum A₃, p ∈ V₃ → PrimeSpectrum.comap (algebraMap A₂ A₃) p ∈ V₂)
    (B₂ Cl : Type) [CommRing B₂] [CommRing Cl] [Algebra B₂ Cl]
    [Algebra B₂ (henselianOrigin A₃)] (j : A₂ →+* B₂)
    (hcomp : ∀ a : A₂, algebraMap B₂ (henselianOrigin A₃) (j a) =
      algebraMap A₃ (henselianOrigin A₃) (algebraMap A₂ A₃ a))
    (hV : ∀ (Q : Ideal Cl) [Q.IsPrime],
      (⟨Q.comap ((algebraMap B₂ Cl).comp j), Ideal.comap_isPrime _ Q⟩ : PrimeSpectrum A₂) ∈ V₂ →
        Algebra.IsEtaleAt B₂ Q) :
    ∀ (Q : Ideal (henselianOrigin A₃ ⊗[B₂] Cl)) [hQ : Q.IsPrime],
      (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin A₃)
        (henselianOrigin A₃ ⊗[B₂] Cl)))) ⟨Q, hQ⟩ ∈ originalOpen A₃ V₃ →
        Algebra.IsEtaleAt (henselianOrigin A₃) Q := by
  intro Q hQ hQV
  set hO₃ := henselianOrigin A₃
  refine isEtaleAt_tensor_of_isEtaleAt B₂ hO₃ Cl Q (hV _ ?_)
  have hQV' : PrimeSpectrum.comap (algebraMap A₃ hO₃)
      (PrimeSpectrum.comap (algebraMap hO₃ (hO₃ ⊗[B₂] Cl)) ⟨Q, hQ⟩) ∈ V₃ := hQV
  convert hV₃ _ hQV' using 1
  apply PrimeSpectrum.ext
  change Ideal.comap _ (Ideal.comap _ Q) = Ideal.comap _ (Ideal.comap _ (Ideal.comap _ Q))
  simp only [Ideal.comap_comap]
  refine congrArg (fun f : A₂ →+* hO₃ ⊗[B₂] Cl ↦ Ideal.comap f Q) (RingHom.ext fun a ↦ ?_)
  change Algebra.TensorProduct.includeRight (algebraMap B₂ Cl (j a)) =
    algebraMap hO₃ (hO₃ ⊗[B₂] Cl) (algebraMap A₃ hO₃ (algebraMap A₂ A₃ a))
  rw [AlgHom.commutes, ← hcomp]
  rfl

end WeilConjectures.Etale
end

end
