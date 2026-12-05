-- Prove2me | Theorems.hex_19.hex_ae.Thm_WeilConjectures_PoincareDuality_AcycLocal_tensorConnected_osh
-- name    : WeilConjectures.PoincareDuality.AcycLocal.tensorConnected_osh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:16.513772+00:00
-- url     : https://prove2.me/theorems/19aedf82-aca4-5621-94a0-cf13d39d5c22
-- title:
--   Connectedness of the generic fibre over a strict henselization
-- statement:
--   For $\varphi:A\to K$ with $K$ algebraic over $A$, $\mathcal O^{sh}_a\otimes_AK$ has no nontrivial idempotent.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), Lemme 2.5 and its proof, p. 128 (PDF p. 135): the geometric fibres of Spec A{t} over Spec A are connected, of cohomological dimension ≤ 1 and 1-aspherical. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_55.Def_WeilConjectures_PoincareDuality_AcycLocalReduce

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial IsLocalRing
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.Etale.Henselization
variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of A[X]))
variable [hPm : (Px a).IsMaximal] (hPc : (Px a).comap C = maximalIdeal A)
include hPc

theorem WeilConjectures.PoincareDuality.AcycLocal.tensorConnected_osh {K : Type} [Field K] (φ : A →+* K) (hφ : IsAlgOver φ) :
    TensorConnected (baseOSh a) φ := by sorry
