-- Prove2me | solution 1 for WeilConjectures.Etale.B7.killsRestrictedTorsionClasses_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:06:36.361165+00:00
-- url     : https://prove2.me/submissions/74e9150a-7420-410a-8d55-7ffea8d33842

import Mathlib
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_Etale_LambdaInjKillHeavy1
import Definitions.hex_cc.hex_4d.Def_WeilConjectures_Etale_TorsionClassKillingHeavy2
import Definitions.hex_16.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.killsRestrictedTorsionClasses_of_cover`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private FiniteFields.Etale.middleLiftCover FiniteFields.Etale.relationCover FiniteFields.Etale.relationPointCover FiniteFields.Etale.relationPointIndex FiniteFields.Etale.relationPointMiddleCoefficient FiniteFields.Etale.relationPointMiddleSubgroup FiniteFields.Etale.relationPointParameter FiniteFields.Etale.relationPointScheme FiniteFields.Etale.relationPulledSequence from Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale
open private middleLiftCover relationCover relationPointCover relationPointIndex relationPointMiddleCoefficient relationPointMiddleSubgroup relationPointParameter relationPointScheme relationPulledSequence from Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

section LocalConstantExtension

variable {X : Scheme.{u}} (S : ShortComplex (SmallEtaleAbelianSheaf X))
  (hS : S.ShortExact) (A C : Ab.{u + 1})
  (eA : S.X₁ ≅ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj A)
  (eC : S.X₃ ≅ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C)
  [Finite (ToType A)] [Finite (ToType C)]

include hS

include A eA

private instance relationPointMiddleCoefficient_finite
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    Finite (ToType (relationPointMiddleCoefficient S hS A C eA eC j y)) := by
  let f : ToType A × ToType C →
      ToType (relationPointMiddleCoefficient S hS A C eA eC j y) :=
    fun ac => ⟨relationPointParameter S hS A C eA eC j y ac, ⟨ac, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨z, ⟨ac, rfl⟩⟩
  exact ⟨ac, rfl⟩

end LocalConstantExtension

section GlobalConstantExtension

variable {X : Scheme.{u}}
  (S : ShortComplex (SmallEtaleAbelianSheaf X))
  (hS : S.ShortExact)

include hS

end GlobalConstantExtension

end FiniteFields.Etale
end

end

section

open private FiniteFields.Etale.smallEtaleMap FiniteFields.Etale.smallEtaleMap_compatiblePreserving FiniteFields.Etale.smallEtaleMap_coverPreserving from Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale
open private smallEtaleMap smallEtaleMap_compatiblePreserving smallEtaleMap_coverPreserving from Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry
open CategoryTheory.MorphismProperty

universe u

private instance smallEtaleMap_isContinuous {X : Scheme.{u}} (U : SmallEtaleSite X) :
    (smallEtaleMap U).IsContinuous
      (smallEtaleSiteTopology U.left) (smallEtaleSiteTopology X) :=
  Functor.isContinuous_of_coverPreserving
    (smallEtaleMap_compatiblePreserving U) (smallEtaleMap_coverPreserving U)

end FiniteFields.Etale
end

end

section

open private FiniteFields.Etale.finiteLocallyConstantMorphismCoefficient FiniteFields.Etale.finiteLocallyConstantMorphismCover from Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace FiniteFields.Etale
open private finiteLocallyConstantMorphismCoefficient finiteLocallyConstantMorphismCover from Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

private instance finiteLocallyConstantCokernelCoefficient_finite
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    Finite (ToType (cokernel (finiteLocallyConstantMorphismCoefficient φ P Q j))) := by
  letI := Q.coefficient_finite j.1.2
  apply Finite.of_surjective
    (cokernel.π (finiteLocallyConstantMorphismCoefficient φ P Q j))
  rw [← AddCommGrpCat.epi_iff_surjective]
  infer_instance

end FiniteFields.Etale
end

end

section

attribute [local instance] WeilConjectures.Etale.B7.hasFiniteBiproducts_smallEtaleAbelianSheaf

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open TorsionKilling

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- Killing restricted classes by finite covers over a noetherian ring -/
theorem _root_.solution [IsNoetherianRing A]
    (hdom : ∀ (n : ℕ) (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
      (M : Ab.{u + 1}) [Finite (ToType M)], CoverKills B (I.map (algebraMap A B)) (n + 1) M) :
    GabberAffine.KillsRestrictedTorsionClasses (HenselPair.specMk I) := by
  intro q F hF ξ
  let i := HenselPair.specMk I
  obtain ⟨K, _, _, D, c, ⟨hc⟩, ⟨eF⟩, hD⟩ := TorsionColim.exists_isColimit_constructible F hF
  have : PreservesColimitsOfShape K (smallEtalePullback i) :=
    (smallEtalePullbackPushforwardAdjunction i).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hc' : IsColimit ((smallEtalePullback i).mapCocone c) := isColimitOfPreserves _ hc
  let ξ' := ξ.comp (Ext.mk₀ ((smallEtalePullback i).map eF.inv)) (add_zero (q + 1))
  obtain ⟨k, y, hy⟩ := (CohColim.extCommutes_topL (X := Spec (CommRingCat.of (A ⧸ I))) (q + 1)
    hc').surj ξ'
  obtain ⟨G', m, N, hm, hN, hNG, hk⟩ :=
    killsH_of_constructible I (q + 1) (hdom q) (D.obj k) (hD k) y
  let g : D.obj k ⟶ F := c.ι.app k ≫ eF.hom
  have hG' : HenselPair.IsTorsionSheaf G' := LambdaInj.isTorsionSheaf_of_nsmul_id hN hNG
  refine ⟨pushout g m, pushout.inl g m, inferInstance,
    LambdaInj.isTorsionSheaf_pushout g m hF hG', ?_⟩
  have hy' : y.comp (Ext.mk₀ ((smallEtalePullback i).map (c.ι.app k))) (add_zero (q + 1)) = ξ' :=
    hy
  have hξ : ξ = y.comp (Ext.mk₀ ((smallEtalePullback i).map g)) (add_zero (q + 1)) := by
    rw [Functor.map_comp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hy',
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]
  change ξ.comp (Ext.mk₀ ((smallEtalePullback i).map (pushout.inl g m))) (add_zero (q + 1)) = 0
  rw [hξ, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp,
    pushout.condition, Functor.map_comp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    hk, Ext.zero_comp]

end WeilConjectures.Etale.B7
end

end
