-- Prove2me | solution 1 for NCFactorClosure607.Circuits.removal_of_right_cofactor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:57:49.45826+00:00
-- url     : https://prove2.me/submissions/13b327e1-75c4-4340-bc87-cfea15689603

import Mathlib
import Theorems.hex_38.hex_71.Thm_NCFactorClosure607_Circuits_Aux_cofactorMap_eq_subst
import Theorems.hex_f4.hex_8e.Thm_NCFactorClosure607_Circuits_Aux_subst_removal

open NCFactorClosure607.Circuits

theorem solution {F : Type*} [Field F] {X : Type*}
    (h : FreeAlgebra F X) (data : CofactorData F X) (hb : 1 ≤ data.b)
    (hdata : data.ValidFor h) :
    (∀ r : FreeMonoid X, data.cofactorMap (wordPoly r * h) = wordPoly r) ∧
      ∀ g : FreeAlgebra F X, data.cofactorMap (g * h) = g := by
  have key : ∀ g : FreeAlgebra F X, data.cofactorMap (g * h) = g := fun g => by
    rw [Aux.cofactorMap_eq_subst data hb]
    exact Aux.subst_removal h data hb hdata g
  exact ⟨fun r => key _, key⟩
