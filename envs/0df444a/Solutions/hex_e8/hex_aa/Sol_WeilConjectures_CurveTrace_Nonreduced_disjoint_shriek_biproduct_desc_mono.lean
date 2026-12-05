-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.disjoint_shriek_biproduct_desc_mono
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:37:16.543799+00:00
-- url     : https://prove2.me/submissions/82ea4000-5418-4e2c-be0b-954434e009b8

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Theorems.hex_a7.hex_83.Thm_WeilConjectures_Etale_B7_mono_of_fibers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.disjoint_shriek_biproduct_desc_mono`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem mono_biproduct_desc_of_unique_support {C : Type*}
    [Category C] [Preadditive C] [HasFiniteBiproducts C] {I : Type} [Fintype I]
    (A : I → C) {B : C} (a : ∀ i, A i ⟶ B) (active : I → Prop)
    (hActive : ∀ i j, active i → active j → i = j)
    (hZero : ∀ i, ¬active i → IsZero (A i))
    (hMono : ∀ i, Mono (a i)) : Mono (biproduct.desc a) := by
  classical
  constructor
  intro D x y h
  apply biproduct.hom_ext
  intro i
  by_cases hi : active i
  · have heq : biproduct.desc a = biproduct.π A i ≫ a i := by
      apply biproduct.hom_ext'
      intro j
      by_cases hj : j = i
      · subst j
        rw [biproduct.ι_desc, biproduct.ι_π_self_assoc]
      · rw [biproduct.ι_desc, biproduct.ι_π_ne_assoc A hj, zero_comp]
        exact (hZero j (fun h => hj (hActive j i h hi))).eq_of_src _ _
    rw [heq, ← Category.assoc, ← Category.assoc] at h
    letI := hMono i
    exact (cancel_mono (a i)).mp h
  · exact (hZero i hi).eq_of_tgt _ _

/-- A sum of monomorphisms from extensions by zero with disjoint supports is a monomorphism -/
theorem _root_.solution
    {P : Scheme.{0}} {I : Type} [Fintype I] (V : I → Scheme.{0})
    (u : ∀ i, V i ⟶ P) [∀ i, IsOpenImmersion (u i)]
    (F : ∀ i, SmallEtaleAbelianSheaf (V i)) (B : SmallEtaleAbelianSheaf P)
    (a : ∀ i, (shriek (u i)).obj (F i) ⟶ B)
    (ha : ∀ i, Mono (a i))
    (hd : Pairwise (fun i j => Disjoint (Set.range (u i)) (Set.range (u j)))) :
    Mono (biproduct.desc a) := by
  apply WeilConjectures.Etale.B7.mono_of_fibers
  intro Ω _ _ s
  let S := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  let A := fun i => (shriek (u i)).obj (F i)
  have : PreservesFiniteLimits S := inferInstanceAs
    (PreservesFiniteLimits ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})))
  have : S.Additive := Functor.additive_of_preserves_binary_products S
  change Mono (S.map (biproduct.desc a))
  rw [← biproduct.mapBiproduct_hom_desc S A a]
  have hMono (i) : Mono (S.map (a i)) := by
    have := ha i
    infer_instance
  have h := mono_biproduct_desc_of_unique_support (S.obj ∘ A)
    (fun i => S.map (a i)) (fun i => s default ∈ Set.range (u i))
    (fun i j hi hj => by
      by_contra hij
      exact Set.disjoint_left.mp (hd hij) hi hj)
    (fun i hi => TraceFlat.isZero_shriekStalkOffOpen (u i) s hi (F i)) hMono
  infer_instance

end WeilConjectures.CurveTrace.Nonreduced
end

end
