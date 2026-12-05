-- Prove2me | solution 1 for WeilConjectures.Etale.tHens_mem_range_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:59.981783+00:00
-- url     : https://prove2.me/submissions/4ab61579-d7f3-4436-a44c-f2e9e4914d6c

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tHens_mem_range_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

section EtaleHom

variable {R : Type} [CommRing R] {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end EtaleHom

section LiftOut

variable {R : Type}
  [CommRing R]
  (I : Ideal R)
  {C : Type}
  [CommRing C]
  [Algebra R C]
  (J : Ideal C)
  [HenselianRing C J]

lemma exists_ι_eq (x : pairHenselization I) :
    ∃ (j : PairNbhd I) (b : (pairAlg I).obj j), (colimit.ι (pairAlg I) j).hom b = x := by
  haveI : PreservesColimit (pairRing I) (forget CommRingCat.{0}) :=
    (preservesColimitsOfShape_forget_pairNbhd I).preservesColimit
  exact Concrete.isColimit_exists_rep (pairRing I) (isColimitPairRingCocone I) x

end LiftOut

end WeilConjectures.Etale.Henselization
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits
open WeilConjectures.Etale.Henselization WeilConjectures.Etale
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Elements of $A\{t\}$ come from étale $A[t]$-algebras -/
theorem _root_.solution (A : Type) [CommRing A] (I : Ideal A) (s : THens A I) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A[X] B) (_ : Algebra.Etale A[X] B)
      (φ : B →ₐ[A[X]] THens A I), s ∈ φ.range := by
  obtain ⟨j, b, rfl⟩ := exists_ι_eq (tIdeal A I) s
  exact ⟨(pairAlg (tIdeal A I)).obj j, inferInstance, inferInstance, inferInstance,
    (colimit.ι (pairAlg (tIdeal A I)) j).hom, b, rfl⟩

end WeilConjectures.Etale
end

end
