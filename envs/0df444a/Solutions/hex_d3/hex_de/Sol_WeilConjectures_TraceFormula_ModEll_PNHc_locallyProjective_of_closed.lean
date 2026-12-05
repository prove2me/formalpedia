-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.PNHc.locallyProjective_of_closed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:14.833269+00:00
-- url     : https://prove2.me/submissions/33255288-eb2f-4f5f-8dfd-02d9236bb10f

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.PNHc.locallyProjective_of_closed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Closed subschemes of a projective bundle are locally projective -/
theorem _root_.solution (K : Type) [Field K] {X X' : Scheme.{0}}
    (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g] (N : ℕ)
    (c : X' ⟶ pullback (ProjSpace.π K N) g) [IsClosedImmersion c] :
    LocallyProjective K (c ≫ pullback.snd (ProjSpace.π K N) g) := by
  intro x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let A : Type := Γ(X, V)
  let u : Spec (.of A) ⟶ X := hV.fromSpec
  let h : Spec (.of A) ⟶ Spec (.of K) := u ≫ g
  let φ := Spec.preimage h
  letI : Algebra K A := φ.hom.toAlgebra
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap K A)) = h := by
    change Spec.map (CommRingCat.ofHom φ.hom) = h
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hft : Algebra.FiniteType K A := by
    have : LocallyOfFiniteType h := inferInstance
    rw [← hspec, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at this
    exact RingHom.finiteType_algebraMap.mp this
  let p := c ≫ pullback.snd (ProjSpace.π K N) g
  let Q := pullback (ProjSpace.π K N) g

  have hQA : IsPullback (pullback.snd u (pullback.snd (ProjSpace.π K N) g) ≫
      pullback.fst (ProjSpace.π K N) g) (pullback.fst u (pullback.snd (ProjSpace.π K N) g))
      (ProjSpace.π K N) h :=
    (IsPullback.of_hasPullback u (pullback.snd (ProjSpace.π K N) g)).flip.paste_horiz
      (IsPullback.of_hasPullback (ProjSpace.π K N) g)
  have hPA := ProjSpace.isPullback_map K A N
  rw [hspec] at hPA
  let e := hQA.isoIsPullback _ _ hPA
  have he : e.hom ≫ ProjSpace.π A N = pullback.fst u (pullback.snd (ProjSpace.π K N) g) :=
    hQA.isoIsPullback_hom_snd _ _ hPA

  let m : pullback u p ⟶ pullback u (pullback.snd (ProjSpace.π K N) g) :=
    pullback.lift (pullback.fst u p) (pullback.snd u p ≫ c) (by
      rw [pullback.condition, Category.assoc])
  have hm₁ : m ≫ pullback.fst u (pullback.snd (ProjSpace.π K N) g) = pullback.fst u p :=
    pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd u (pullback.snd (ProjSpace.π K N) g) = pullback.snd u p ≫ c :=
    pullback.lift_snd _ _ _
  have hsq : IsPullback (pullback.snd u p) m c (pullback.snd u (pullback.snd (ProjSpace.π K N) g)) := by
    refine IsPullback.of_bot ?_ hm₂.symm
      (IsPullback.of_hasPullback u (pullback.snd (ProjSpace.π K N) g)).flip
    rw [hm₁]
    exact (IsPullback.of_hasPullback u p).flip
  have : IsClosedImmersion m :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq inferInstance
  refine ⟨A, inferInstance, inferInstance, hft, u, inferInstance, N, m ≫ e.hom, inferInstance,
    ?_, ?_⟩
  · rw [IsAffineOpen.range_fromSpec]; exact hxV
  · rw [PN.toSpec_eq_π, Category.assoc, he, hm₁]

end WeilConjectures.TraceFormula.ModEll.PNHc
end

end
