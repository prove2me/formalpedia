-- Prove2me | solution 1 for WeilConjectures.Etale.subsingleton_H_of_ringRetract
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:22.797911+00:00
-- url     : https://prove2.me/submissions/eed5fe8d-ffc4-4290-847c-5623f7b1b0bb

import Mathlib
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Theorems.hex_b1.hex_7e.Thm_WeilConjectures_Etale_subsingleton_H_of_comp_injective
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.subsingleton_H_of_ringRetract`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Vanishing passes to retracts -/
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (χ : R →+* S)
    (lam : S →+* R) (h : ∀ x, lam (χ x) = x) (Λ : Ab.{1}) (v : ℕ)
    (hS : Subsingleton (SmallEtaleCohomology (Spec (.of S)) (const (Spec (.of S)) Λ) v)) :
    Subsingleton (SmallEtaleCohomology (Spec (.of R)) (const (Spec (.of R)) Λ) v) := by
  have hc : CommRingCat.ofHom χ ≫ CommRingCat.ofHom lam = 𝟙 (CommRingCat.of R) := by
    ext x; exact h x
  refine subsingleton_H_of_comp_injective (Spec.map (CommRingCat.ofHom lam))
    (Spec.map (CommRingCat.ofHom χ)) Λ v ?_ hS
  rw [← Spec.map_comp, hc, Spec.map_id]
  intro x y hxy
  rwa [pullbackH_id, pullbackH_id] at hxy

end WeilConjectures.Etale
end

end
