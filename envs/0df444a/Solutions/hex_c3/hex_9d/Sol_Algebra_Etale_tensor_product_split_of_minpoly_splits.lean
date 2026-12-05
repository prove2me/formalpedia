-- Prove2me | solution 1 for Algebra.Etale.tensor_product_split_of_minpoly_splits
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:42.758656+00:00
-- url     : https://prove2.me/submissions/21b751e7-704b-4c4a-9441-3a5e80e7c5d2

import Mathlib
import Theorems.hex_9f.hex_81.Thm_Algebra_Etale_etale_field_product_separable_extensions
import Theorems.hex_6a.hex_1d.Thm_Algebra_Etale_tensor_field_factor_algebraMap_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.Etale.tensor_product_split_of_minpoly_splits`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open scoped TensorProduct

universe u v w z

open Polynomial

namespace Algebra.Etale

/-- A finite separable extension splits over a field where its minimal polynomial splits -/
theorem _root_.solution
    {K : Type u} {E : Type v} {L : Type w}
    [hFieldK : Field K] [hFieldE : Field E] [hFieldL : Field L]
    [hAlgebraKE : Algebra K E] [hAlgebraKL : Algebra K L]
    [hFiniteKE : Module.Finite K E] [hSeparableKE : Algebra.IsSeparable K E]
    (pb : PowerBasis K E)
    (hSplit : ((minpoly K pb.gen).map (algebraMap K L)).Splits) :
    ∃ (J : Type (max v w)) (hFiniteJ : Finite J),
      Nonempty ((L ⊗[K] E) ≃ₐ[L] (J → L)) := by
  classical
  letI hFormallyEtaleKE : Algebra.FormallyEtale K E :=
    Algebra.FormallyEtale.of_isSeparable K E
  letI hFinitePresentationKE : Algebra.FinitePresentation K E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI hEtaleKE : Algebra.Etale K E :=
    ⟨hFormallyEtaleKE, hFinitePresentationKE⟩
  obtain ⟨J, hFiniteJ, F, hFieldF, hAlgebraLF, e, hF⟩ :=
    (etale_field_product_separable_extensions L (L ⊗[K] E)).mp inferInstance
  letI hFields : ∀ j, Field (F j) := hFieldF
  letI hAlgebras : ∀ j, Algebra L (F j) := hAlgebraLF
  have hsurj : ∀ j : J, Function.Surjective (algebraMap L (F j)) := by
    intro j
    letI hAlgebraKF : Algebra K (F j) :=
      ((algebraMap L (F j)).comp (algebraMap K L)).toAlgebra
    letI hTowerKLF : IsScalarTower K L (F j) :=
      IsScalarTower.of_algebraMap_eq' rfl
    let q : L ⊗[K] E →ₐ[L] F j := (Pi.evalAlgHom L F j).comp e.toAlgHom
    exact Algebra.Etale.tensor_field_factor_algebraMap_surjective pb hSplit q
      ((Function.surjective_eval j).comp e.surjective)
  let es (j : J) : F j ≃ₐ[L] L :=
    (AlgEquiv.ofBijective (Algebra.ofId L (F j))
      ⟨(algebraMap L (F j)).injective, hsurj j⟩).symm
  exact ⟨J, hFiniteJ, ⟨e.trans (AlgEquiv.piCongrRight es)⟩⟩

end Algebra.Etale

end
