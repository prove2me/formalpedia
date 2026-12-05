-- Prove2me | solution 1 for WeilConjectures.Etale.exists_stage_monoFactor_of_limit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:27:33.994048+00:00
-- url     : https://prove2.me/submissions/9b9ab79c-6bbe-41af-8fe9-2781015b2565

import Mathlib
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_ae.hex_1e.Thm_WeilConjectures_Etale_exists_pullback_hom_eq_zero_of_inverseLimit_eq_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_stage_monoFactor_of_limit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

private theorem pullbackAdditive {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (smallEtalePullback f).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    infer_instance)

private theorem pullback_zero_refinement {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {F G : SmallEtaleAbelianSheaf Z} (m : F ⟶ G) (h : (smallEtalePullback g).map m = 0) :
    (smallEtalePullback (f ≫ g)).map m = 0 := by
  have := pullbackAdditive f
  have hn := (smallEtalePullbackComp f g).hom.naturality m
  rw [Functor.comp_map, h, CategoryTheory.Functor.map_zero, comp_zero] at hn
  rw [← cancel_mono ((smallEtalePullbackComp f g).hom.app G), hn, zero_comp]

/-- A factorization through a monomorphism descends to a stage -/
theorem _root_.solution {I : Type} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) [TopologicalSpace.NoetherianSpace (D.obj i)]
    {F L G : SmallEtaleAbelianSheaf (D.obj i)} (m : F ⟶ G) (β : L ⟶ G)
    (hF : IsConstructibleTorsion F) (hL : IsConstructibleTorsion L)
    (hG : IsConstructibleTorsion G)
    (hMono : Mono ((smallEtalePullback (c.π.app i)).map β))
    (hFactor : ∃ α, α ≫ (smallEtalePullback (c.π.app i)).map β =
      (smallEtalePullback (c.π.app i)).map m) :
    ∃ (k : I) (g : k ⟶ i)
      (α : (smallEtalePullback (D.map g)).obj F ⟶ (smallEtalePullback (D.map g)).obj L),
      Mono ((smallEtalePullback (D.map g)).map β) ∧
        α ≫ (smallEtalePullback (D.map g)).map β = (smallEtalePullback (D.map g)).map m := by
  let P := smallEtalePullback (c.π.app i)
  have hAdd : P.Additive := pullbackAdditive _
  obtain ⟨α₀, hα₀⟩ := hFactor
  change α₀ ≫ P.map β = P.map m at hα₀
  have hMono₀ : Mono (P.map β) := hMono
  have hk : P.map (kernel.ι β) = 0 := by
    apply zero_of_comp_mono (P.map β)
    rw [← CategoryTheory.Functor.map_comp, kernel.condition, CategoryTheory.Functor.map_zero]
  have hq : P.map (m ≫ cokernel.π β) = 0 := by
    rw [CategoryTheory.Functor.map_comp, ← hα₀, Category.assoc,
      ← CategoryTheory.Functor.map_comp, cokernel.condition, CategoryTheory.Functor.map_zero,
      comp_zero]
  obtain ⟨j, a, ha⟩ := exists_pullback_hom_eq_zero_of_inverseLimit_eq_zero D c hc i _
    (isConstructibleTorsion_kernel β hL hG) hL hk
  obtain ⟨l, b, hb⟩ := exists_pullback_hom_eq_zero_of_inverseLimit_eq_zero D c hc i _
    hF (isConstructibleTorsion_cokernel β hL hG) hq
  obtain ⟨k, g, t, hgt⟩ := IsCofiltered.cospan a b
  have hk' := pullback_zero_refinement (D.map g) (D.map a) _ ha
  have hq' := pullback_zero_refinement (D.map t) (D.map b) _ hb
  rw [← CategoryTheory.Functor.map_comp] at hk' hq'
  rw [← hgt] at hq'
  let Q := smallEtalePullback (D.map (g ≫ a))
  have hAddQ : Q.Additive := pullbackAdditive _
  have hlim : PreservesFiniteLimits Q := smallEtalePullback_preservesFiniteLimits _
  have hcolim : PreservesFiniteColimits Q := smallEtalePullback_preservesFiniteColimits _
  have hMonoQ : Mono (Q.map β) := by
    apply Abelian.mono_of_kernel_ι_eq_zero
    rw [← PreservesKernel.iso_inv_ι Q β, hk', comp_zero]
  have hq'' : Q.map m ≫ cokernel.π (Q.map β) = 0 := by
    rw [← PreservesCokernel.π_iso_hom Q β, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, hq', zero_comp]
  let a' := kernel.lift (cokernel.π (Q.map β)) (Q.map m) hq''
  refine ⟨k, g ≫ a, a' ≫ inv (Abelian.factorThruImage (Q.map β)), hMonoQ, ?_⟩
  have hi : inv (Abelian.factorThruImage (Q.map β)) ≫ Q.map β = Abelian.image.ι (Q.map β) :=
    (congrArg (inv (Abelian.factorThruImage (Q.map β)) ≫ ·) (Abelian.image.fac (Q.map β)).symm).trans
      (by simp)
  rw [Category.assoc, hi]
  exact kernel.lift_ι _ _ _

end WeilConjectures.Etale
end

end
