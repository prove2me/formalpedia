-- Prove2me | solution 1 for WeilConjectures.Etale.isConstructibleTorsion_image
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:53.681152+00:00
-- url     : https://prove2.me/submissions/db179a3f-da91-4b36-b6b7-2a20d3923cac

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isConstructibleTorsion_image`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

theorem isConstructibleTorsion_abelianImage {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion (Abelian.image φ) :=
  isConstructibleTorsion_kernel (cokernel.π φ) hG (isConstructibleTorsion_cokernel φ hF hG)

/-- The image of a morphism of constructible torsion sheaves is constructible -/
theorem _root_.solution {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion (Limits.image φ) :=
  (isConstructibleTorsion_iso (Abelian.imageIsoImage φ)).mp
    (isConstructibleTorsion_abelianImage φ hF hG)

variable [QuasiSeparatedSpace X]

end WeilConjectures.Etale
end

end
