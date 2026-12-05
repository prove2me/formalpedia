-- Prove2me | solution 1 for WeilConjectures.GaloisCohomology.face_comp_iotan
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:24.244228+00:00
-- url     : https://prove2.me/submissions/a29abe71-a8d2-45fd-880f-97dffe9a7483

import Mathlib
import Definitions.hex_c8.hex_87.Def_WeilConjectures_GaloisCohomology_AmitsurComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.GaloisCohomology.face_comp_iotan`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable (A B : Type) [Field A] [Field B] [Algebra A B]

/-- Face maps of the Amitsur complex commute with the coface maps of B -/
theorem _root_.solution (n : ℕ) (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (face A B n i).comp (ιn A B n k) = ιn A B (n + 1) (i.succAbove k) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · ext b g
    simp only [face_zero, AlgHom.comp_apply, Fin.succAbove_zero, ιn_apply]
    change g 0 (Fin.partialProd (Fin.tail g) k b) = _
    rw [Fin.partialProd_succ']
    rfl
  · ext b g
    simp only [face_succ, AlgHom.comp_apply, ιn_apply]
    change Fin.partialProd (Fin.contractNth j (· * ·) g) k b = _
    rw [Fin.partialProd_contractNth]
    rfl

open Additive

end WeilConjectures.GaloisCohomology
end

end
