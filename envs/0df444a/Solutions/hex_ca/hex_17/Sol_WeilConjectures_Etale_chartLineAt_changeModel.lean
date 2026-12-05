-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_changeModel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:28.341979+00:00
-- url     : https://prove2.me/submissions/965c4281-0555-43c1-a9a3-f04624ebac26

import Mathlib
import Definitions.hex_6b.hex_98.Def_WeilConjectures_Etale_ChartLineAtHeavy
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_90.hex_e2.Thm_WeilConjectures_Etale_lerayShriekCorner_changeTotal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_changeModel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Changing the model of the structure map in the line chart trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {x : X ⟶ Spec (.of K)}
    (c c' : Model x) (hc : LocallyProjective K c.p) (hc' : LocallyProjective K c'.p) :
    ∃ θ : CurveTr.Dsh ℓ X ⋙ higher c (2 * 1) ≅ CurveTr.Dsh ℓ X ⋙ higher c' (2 * 1),
      ∀ (u : X ⟶ Spec (.of (Polynomial K))) [Flat u] [LocallyOfFinitePresentation u]
        [LocallyQuasiFinite u] (hu : u ≫ (P1.ιU K ≫ P1.π K) = x)
        (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p),
        chartLineAt ℓ hℓ K u a ha hu c hc = θ.hom ≫ chartLineAt ℓ hℓ K u a ha hu c' hc' := by
  let w := Spec.map (CommRingCat.ofHom (algebraMap K K))
  letI : LocallyOfFiniteType w := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine ⟨lerayIndependentHigher w c.j c.p c'.j c'.p hc hc' (c.fac.trans c'.fac.symm) (CurveTr.Dsh ℓ X)
    (constantLevelComplex_isLevel ℓ X) (2 * 1), ?_⟩
  intro u _ _ _ hu a _ ha
  letI : IsLocallyNoetherian (Spec (.of (Polynomial K))) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (Polynomial K))))
  have hr : LocallyProjective K (P1.π K) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K K (Iso.refl (Spec (.of K)))
  letI : SmoothOfRelativeDimension 1 (P1.ιU K ≫ P1.π K) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU K ≫ P1.π K))
  have hfin : LocallyQuasiFinite (a.j ≫ a.p) := a.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
  have hdim₀ (y : Spec (.of (Polynomial K))) : topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (a.j ≫ a.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a.j ≫ a.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim (s : Spec (.of K)) : topologicalKrullDim ↥((P1.ιU K ≫ P1.π K).base ⁻¹' {s}) ≤ 1 :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (P1.ιU K ≫ P1.π K) 1 s
  have hfac (cc : Model x) : cc.j ≫ cc.p = ((a.j ≫ a.p) ≫ P1.ιU K) ≫ P1.π K := by
    rw [cc.fac, a.fac, Category.assoc, hu]
  have hY : IsUnit (ℓ : Γ(Spec (.of (Polynomial K)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) ≫ w) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := isUnit_natCast w ℓ hℓ
  haveI : ∀ n, ((lerayShriekAb a.j a.p).obj
      ((CurveTr.Dsh ℓ X ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj n)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun n ↦ finiteFirst_isLE_first ℓ a.j a.p n
  obtain ⟨R, hR⟩ : ∃ R, ∀ (cc : Model x) (hcc : LocallyProjective K cc.p),
      chartLineAt ℓ hℓ K u a ha hu cc hcc =
        (lerayNativeLevelsNatIso w cc.j cc.p (P1.ιU K) (P1.π K) a.j a.p hcc hr ha (hfac cc) 1 0 ℓ
          hdim hdim₀ hY hS).hom ≫ R :=
    ⟨_, fun _ _ ↦ rfl⟩
  rw [hR c hc, hR c' hc',
    lerayNativeLevelsNatIso_eq_shriekCorner w c.j c.p (P1.ιU K) (P1.π K) a.j a.p hc hr ha (hfac c) 1 0 ℓ
      hdim hdim₀ hY hS,
    lerayNativeLevelsNatIso_eq_shriekCorner w c'.j c'.p (P1.ιU K) (P1.π K) a.j a.p hc' hr ha (hfac c') 1 0 ℓ
      hdim hdim₀ hY hS,
    lerayShriekCorner_changeTotal w c'.j c'.p c.j c.p (P1.ιU K) (P1.π K) a.j a.p hc' hc hr ha
      (hfac c') (hfac c) 1 0 ℓ hdim hS]
  simp only [Iso.trans_hom, Category.assoc]

end WeilConjectures.Etale
end

end
