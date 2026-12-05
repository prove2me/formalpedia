-- Prove2me | solution 1 for WeilConjectures.Etale.chartBaseTrace_face_unfolded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:20:11.356356+00:00
-- url     : https://prove2.me/submissions/f5bea89c-6358-42a8-9375-a773e55facee

import Mathlib
import Definitions.hex_43.hex_77.Def_WeilConjectures_PoincareDuality_TraceFKChartTopGlobalSections
import Theorems.hex_7e.hex_a3.Thm_WeilConjectures_Etale_chartBaseTrace_face_data

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartBaseTrace_face_unfolded`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

set_option Elab.async false

set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem face_chase {𝒞 𝒮 𝒜 : Type*} [Category 𝒞] [Category 𝒮] [Category 𝒜]
    (HP : 𝒞 ⥤ 𝒜) (E : 𝒮 ⥤ 𝒜) {L₀ L₁ L₂ L₃ L : 𝒮} {m₁ : L₀ ⟶ L₁} {m₂ : L₁ ⟶ L₂}
    {m₃ : L₂ ⟶ L₃} {tW : L₃ ⟶ L} {tW' : L₀ ⟶ L} (h : m₁ ≫ m₂ ≫ m₃ ≫ tW = tW')
    {X' Xb XR XW : 𝒞} {A : 𝒜} (τ : X' ⟶ Xb) (ζ : Xb ⟶ XR) (κ : XR ⟶ XW)
    (R' : HP.obj X' ⟶ E.obj L₀) (Rb : HP.obj Xb ⟶ E.obj L₁) (RR : HP.obj XR ⟶ E.obj L₂)
    (RW : HP.obj XW ⟶ E.obj L₃) (π : E.obj L ⟶ A)
    {ζκ : Xb ⟶ XW} (hz : ζ ≫ κ = ζκ)
    (n₁ : HP.map τ ≫ Rb = R' ≫ E.map m₁) (n₂ : HP.map ζ ≫ RR = Rb ≫ E.map m₂)
    (n₃ : HP.map κ ≫ RW = RR ≫ E.map m₃) :
    HP.map (τ ≫ ζκ) ≫ RW ≫ E.map tW ≫ π = R' ≫ E.map tW' ≫ π := by
  rw [← h, ← hz]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% n₃, reassoc_of% n₂, reassoc_of% n₁]

set_option backward.isDefEq.respectTransparency.types false in

/-- Unfolded reading of a face of the chart base traces -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {W W' : Scheme.{0}} [TopologicalSpace.NoetherianSpace W] [TopologicalSpace.NoetherianSpace W']
    (b : W' ⟶ W) [IsOpenImmersion b] {f : W ⟶ Spec (.of K)} (c : Model f) (hc : LocallyProjective K c.p)
    (hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥(f.base ⁻¹' {s}) ≤ d)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p) (ν : ℕ)
    (hfc : (b ≫ c.j) ≫ c.p = b ≫ f)
    [Flat (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)] [LocallyOfFinitePresentation (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)]
    [LocallyQuasiFinite (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)]
    (hu' : (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = b ≫ f)
    (hfa : (b ≫ a.j) ≫ a.p = (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)) [IsFinite ({ P := a.P, j := b ≫ a.j, p := a.p, fac := hfa } : Model (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)).p] :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d)).map
          (((shriekCompIso b c.j).hom.app ((CurveTr.Dsh ℓ W').obj ν)) ≫ (shriek c.j).map (((higherDirectImageZeroIso (𝟙 W) ≪≫ smallEtalePushforwardId W).inv.app ((shriek b).obj ((CurveTr.Dsh ℓ W').obj ν))) ≫ (openCounitLevels ℓ b).app ν)) ≫
        @CategoryStruct.comp _ _ _ ((terminalEvaluation (Spec (.of K))).obj ((CurveTr.Dsh ℓ W ⋙ higher c (2 * d)).obj ν)) _
          ((cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.app ((shriek c.j).obj ((CurveTr.Dsh ℓ W).obj ν)))
          ((terminalEvaluation (Spec (.of K))).map ((relativeChartAt ℓ hℓ K d u a ha (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d) hu c hc).app ν) ≫ ((pointConstantSectionsNatIso K).hom.app ((CurveTr.Lseq ℓ).obj ν))) =
      @CategoryStruct.comp _ _ _ ((terminalEvaluation (Spec (.of K))).obj ((CurveTr.Dsh ℓ W' ⋙ higher ({ P := c.P, j := b ≫ c.j, p := c.p, fac := hfc } : Model (b ≫ f)) (2 * d)).obj ν)) _
        ((cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.app ((shriek (b ≫ c.j)).obj ((CurveTr.Dsh ℓ W').obj ν)))
        ((terminalEvaluation (Spec (.of K))).map ((relativeChartAt ℓ hℓ K d (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u) ({ P := a.P, j := b ≫ a.j, p := a.p, fac := hfa } : Model (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)) ha (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d) hu' ({ P := c.P, j := b ≫ c.j, p := c.p, fac := hfc } : Model (b ≫ f)) hc).app ν) ≫ ((pointConstantSectionsNatIso K).hom.app ((CurveTr.Lseq ℓ).obj ν))) := by
  have fc := face_chase (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d))
    (terminalEvaluation (Spec (.of K))) (WeilConjectures.Etale.chartBaseTrace_face_data ℓ hℓ d b c hc hdf u hu a ha ν hfc hu' hfa)
    (Xb := (shriek b ⋙ shriek c.j).obj ((CurveTr.Dsh ℓ W').obj ν))
    (XR := (shriek c.j).obj ((higherDirectImage (𝟙 W) 0).obj ((shriek b).obj ((CurveTr.Dsh ℓ W').obj ν))))
    ((shriekCompIso b c.j).hom.app ((CurveTr.Dsh ℓ W').obj ν))
    ((shriek c.j).map ((higherDirectImageZeroIso (𝟙 W) ≪≫ smallEtalePushforwardId W).inv.app ((shriek b).obj ((CurveTr.Dsh ℓ W').obj ν))))
    ((shriek c.j).map ((openCounitLevels ℓ b).app ν))
    ((cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.app _) ((cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.app _) ((cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.app _) ((cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.app _)
    ((pointConstantSectionsNatIso K).hom.app ((CurveTr.Lseq ℓ).obj ν))
    ((shriek c.j).map_comp _ _).symm
    ((cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.naturality _) ((cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.naturality _) ((cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.naturality _)
  have hk := fc
  exact hk

end WeilConjectures.Etale
end

end
