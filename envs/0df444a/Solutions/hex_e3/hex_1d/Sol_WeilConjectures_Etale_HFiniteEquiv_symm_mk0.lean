-- Prove2me | solution 1 for WeilConjectures.Etale.HFiniteEquiv_symm_mk0
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:32.906575+00:00
-- url     : https://prove2.me/submissions/7727055d-0187-4cbb-b5bb-3e1684788a38

import Mathlib
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HFiniteEquiv_symm_mk0`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- The inverse of `HFiniteEquiv` in degree zero -/
theorem _root_.solution {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] {F : SmallEtaleAbelianSheaf P}
    (φ : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ F) :
    (HFiniteEquiv p F 0).symm (Ext.mk₀ φ) =
      Ext.mk₀ (betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ (smallEtalePushforward p).map φ) := by
  apply (HFiniteEquiv p F 0).injective
  rw [AddEquiv.apply_symm_apply]
  symm
  change (Ext.mk₀ (constIso p (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
    (extAdj (smallEtalePullbackPushforwardAdjunction p) _ F 0
      (Ext.mk₀ (betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ (smallEtalePushforward p).map φ)))
    (zero_add 0) = Ext.mk₀ φ
  rw [extAdj_mk₀, Adjunction.homEquiv_naturality_right_symm, betaConst, adjG, Equiv.symm_apply_apply,
    Ext.mk₀_comp_mk₀, Iso.inv_hom_id_assoc]

end WeilConjectures.Etale
end

end
