-- Prove2me | solution 1 for AddCommGroup.exists_finite_product_zmod
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:09:52.324192+00:00
-- url     : https://prove2.me/submissions/f9482fec-714a-4d16-a46c-c0f1ff506c53

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AddCommGroup.exists_finite_product_zmod`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

/-- A finite abelian group is a finite product of cyclic groups -/
theorem _root_.solution
    (G : Type u) [AddCommGroup G] [Finite G] :
    ∃ (iota : Type) (_ : Fintype iota) (n : iota → ℕ),
      (∀ i, 1 < n i) ∧ Nonempty (G ≃+ ((i : iota) → ZMod (n i))) := by
  classical
  obtain ⟨iota, finiteIota, n, hn, ⟨e⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite' G
  letI finiteIndex : Fintype iota := finiteIota
  exact ⟨iota, finiteIndex, n, hn,
    ⟨e.trans (DirectSum.addEquivProd (fun i : iota => ZMod (n i)))⟩⟩

end
