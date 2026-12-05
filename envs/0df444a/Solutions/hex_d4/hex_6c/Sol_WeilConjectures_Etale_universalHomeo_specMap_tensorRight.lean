-- Prove2me | solution 1 for WeilConjectures.Etale.universalHomeo_specMap_tensorRight
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:21.94339+00:00
-- url     : https://prove2.me/submissions/44b8a1dd-264e-43fd-b7b6-8d5541fadae9

import Mathlib
import Theorems.hex_c8.hex_77.Thm_WeilConjectures_PoincareDuality_AcycLocal_exists_pow_mem_range_tensorRight
import Theorems.hex_c5.hex_22.Thm_WeilConjectures_PoincareDuality_AcycLocal_tensorRight_injective
import Theorems.hex_d8.hex_8e.Thm_WeilConjectures_Etale_universalHomeo_specMap_of_pow
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.universalHomeo_specMap_tensorRight`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- A purely inseparable field extension gives a universal homeomorphism -/
theorem _root_.solution {A : Type} [CommRing A] (B : Type) [CommRing B]
    [Algebra A B] {K : Type} [Field K] (φ : A →+* K) (K₁ : Type) [Field K₁] [Algebra K K₁]
    [IsPurelyInseparable K K₁] :
    letI := φ.toAlgebra; letI := ((algebraMap K K₁).comp φ).toAlgebra
    IsIntegralHom (Spec.map (CommRingCat.ofHom (tensorRight B φ K₁))) ∧
      UniversallyInjective (Spec.map (CommRingCat.ofHom (tensorRight B φ K₁))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (tensorRight B φ K₁))) := by
  letI := φ.toAlgebra; letI := ((algebraMap K K₁).comp φ).toAlgebra
  refine universalHomeo_specMap_of_pow _ (ringExpChar K) (expChar_pos K _)
    (tensorRight_injective B φ K₁) (fun z ↦ exists_pow_mem_range_tensorRight B φ K₁ _ z) ?_
  intro L _ g m x y hxy
  let k : K →+* L := g.comp (Algebra.TensorProduct.includeRight : K →ₐ[A] B ⊗[A] K).toRingHom
  haveI : ExpChar L (ringExpChar K) := expChar_of_injective_ringHom k.injective _
  exact (iterateFrobenius L (ringExpChar K) m).injective (by simpa [iterateFrobenius_def] using hxy)

end WeilConjectures.Etale
end

end
