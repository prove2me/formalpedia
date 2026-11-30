-- Prove2me | solution 1 for SphereOddDegree.projMonodromy_mk_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:38:53.567805+00:00
-- url     : https://prove2.me/submissions/7f328c32-ddb3-4fa7-bc4f-9278cbe15fbf

import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Mathlib.Analysis.Normed.Module.Connected
import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Theorems.hex_12.hex_ba.Thm_SphereOddDegree_eq_projLiftPath


set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) {x y : RP n} (γ : Path x y)
    (e : proj n ⁻¹' {x}) (Γ : C(unitInterval, Sphere n))
    (hΓ : proj n ∘ Γ = γ) (hΓ0 : Γ 0 = (e : Sphere n)) :
    (projMonodromy n (⟦γ⟧ : Path.Homotopic.Quotient x y) e : Sphere n) = Γ 1 := by
  have hstart : γ 0 = proj n (e : Sphere n) := by
    have h0 := congrFun hΓ 0
    rw [Function.comp_apply, hΓ0] at h0
    exact h0.symm
  have h_eq : Γ = projLiftPath n γ (e : Sphere n) hstart :=
    eq_projLiftPath n γ (e : Sphere n) hstart hΓ hΓ0
  have h1 := congrArg (fun f : C(unitInterval, Sphere n) => f 1) h_eq.symm
  have hmono : (projMonodromy n (⟦γ⟧ : Path.Homotopic.Quotient x y) e : Sphere n) = projLiftPath n γ (e : Sphere n) hstart 1 := rfl
  exact hmono.trans h1
end SphereOddDegree
