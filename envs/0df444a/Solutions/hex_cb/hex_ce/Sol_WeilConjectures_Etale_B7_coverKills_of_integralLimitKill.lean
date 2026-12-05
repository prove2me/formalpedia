-- Prove2me | solution 1 for WeilConjectures.Etale.B7.coverKills_of_integralLimitKill
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:29:19.195316+00:00
-- url     : https://prove2.me/submissions/043a3416-4d06-49c9-9da3-ca640613451e

import Mathlib
import Definitions.hex_9c.hex_a6.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy1
import Theorems.hex_c0.hex_25.Thm_WeilConjectures_Etale_B7_ext_top_eq_zero
import Theorems.hex_0b.hex_a5.Thm_WeilConjectures_Etale_B7_liftsPoints_of_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.coverKills_of_integralLimitKill`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

set_option maxHeartbeats 1600000 in

/-- Killing classes on quotients of domains by finite covers -/
theorem _root_.solution (hL : IntegralLimitKill.{u}) (B : Type u) [CommRing B]
    [IsDomain B] (J : Ideal B) (n : ℕ) (M : Ab.{u + 1}) [Finite (ToType M)] :
    CoverKills B J (n + 1) M := by
  intro η
  let R := absIntClosure B
  let S := (B ⧸ J) ⊗[B] R
  let w := wMap B J R

  have hvan := ext_top_eq_zero (OmegaB B) (S := S)
    (Algebra.TensorProduct.includeRight (R := B) (A := B ⧸ J) (B := R)).toRingHom
    (surjective_includeRight B R J) (isAIC_absIntClosure B) M n
  have h0 : η.mapExactFunctor (smallEtalePullback w) = 0 := by
    have hx := hvan ((Ext.mk₀ (GabberAffine.tau w)).comp
      ((η.mapExactFunctor (smallEtalePullback w)).comp (Ext.mk₀ (constIso w M).hom) (add_zero _))
      (zero_add _))
    have h1 := congrArg (fun y ↦ (Ext.mk₀ (inv (GabberAffine.tau w))).comp
      (y.comp (Ext.mk₀ (constIso w M).inv) (add_zero _)) (zero_add _)) hx
    simp only [Ext.zero_comp, Ext.comp_zero] at h1
    rwa [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.hom_inv_id, Ext.comp_mk₀_id, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      IsIso.inv_hom_id, Ext.mk₀_id_comp] at h1
  obtain ⟨T, hT, hTη⟩ := hL B J M n η h0
  have hinj : Function.Injective (algebraMap B T) := by
    intro x y hxy
    apply injective_algebraMap_omega B
    have := congrArg (fun t : T ↦ ((t : R) : OmegaB B)) hxy
    simpa using this
  have : Algebra.IsIntegral B T := Algebra.IsIntegral.of_finite B T
  exact ⟨T, inferInstance, inferInstance, hT, liftsPoints_of_injective hinj, hTη⟩

end WeilConjectures.Etale.B7
end

end
