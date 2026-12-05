-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.yshIsoW_phiY
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:04:11.587892+00:00
-- url     : https://prove2.me/submissions/fec78ea9-cbfd-4d39-a015-adb479fe9f84

import Mathlib
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.yshIsoW_phiY`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

section Geom

variable {W Y : Scheme.{0}}
  {f : Y ⟶ W}
  [QuasiCompact f]
  [QuasiSeparated f]
  {q : Y ⟶ P1 (ULift.{0} ℤ)}
  {c : W ⟶ SZ}
  (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c)
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

variable {W' Y' : Scheme.{0}} {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) (s' : Spec (.of Ω) ⟶ W')

/-- Compatibility of the identification with the projective line -/
theorem _root_.solution :
    letI := (rho g s').hom.toAlgebra
    (yshIsoW (h.paste_horiz hY) s').hom ≫ phiY h s' =
      P1.bcMap (OSh (s' ≫ g)) (OSh s') ≫ (yshIsoW hY (s' ≫ g)).hom := by
  let _ := (rho g s').hom.toAlgebra
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap (OSh (s' ≫ g)) (OSh s'))) = psi g s' := rfl
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, phiY_psh, yshIsoW_hom_psh, yshIsoW_hom_psh_assoc]
    apply hY.hom_ext
    · rw [Category.assoc, Category.assoc, liftP1_q, liftP1_q]
      apply P1_hom_ext
      · rw [Category.assoc, bcMap_toBase, bcMap_toBase, bcMap_toBase]
      · exact SZ_hom_ext _ _
    · rw [Category.assoc, Category.assoc, liftP1_f, h.w, liftP1_f_assoc, bcMap_π_assoc, hψ,
        psi_tc]
  · rw [Category.assoc, Category.assoc, phiY_snd, yshIsoW_hom_snd_assoc, yshIsoW_hom_snd,
      P1.bcMap_π, hψ]

end Geom

end WeilConjectures.TraceFormula.Proj
end

end
