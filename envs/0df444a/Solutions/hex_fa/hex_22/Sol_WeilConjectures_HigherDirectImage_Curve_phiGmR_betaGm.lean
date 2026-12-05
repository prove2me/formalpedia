-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.phiGmR_betaGm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:35:33.558785+00:00
-- url     : https://prove2.me/submissions/e050900d-fae5-4a72-857b-645d0fbf15d4

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6b.hex_bc.Def_WeilConjectures_HigherDirectImage_CurveRootsRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.phiGmR_betaGm`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Algebra

variable {R : Type}
  [CommRing R]
  (N : ℕ)
  [NeZero N]
  {ζ : R}
  (hζ : ζ ^ N = 1)

end Algebra

variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R))

variable (N : ℕ)
  [NeZero N]
  {ζ : R}
  (hζ : ζ ^ N = 1)

section Cover

variable {U : X.Etale}
  {B : CommRingCat.{0}}
  (j : Spec B ⟶ U.left)
  [Etale j]
  (k : ℕ)

end Cover

section Pullback

variable {Y : Scheme.{0}} (g : Y ⟶ X) {L : Type} [Field L] (c' : Y ⟶ Spec (.of L))
  (ρ : R →+* L) (hgc : g ≫ s = c' ≫ Spec.map (CommRingCat.ofHom ρ))

variable (hζ' : IsPrimitiveRoot (ρ ζ) N)

include hgc in

/-- The isomorphism Z/N ≅ μ_N commutes with pullback of units -/
theorem _root_.solution :
    phiGmR s N hζ ≫ betaGm g =
      betaConst g (ZN.{0} N) ≫ (smallEtalePushforward g).map (phiGm c' N hζ') := by
  apply ((constAdj X).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  rw [← cancel_mono ((smallEtalePushforwardTerminalSectionsIso g).hom.app (Gm Y))]
  rw [Category.assoc, Category.assoc]
  erw [(smallEtalePushforwardTerminalSectionsIso g).hom.naturality (phiGm c' N hζ')]
  conv_rhs => rw [← Category.assoc]
  erw [betaConst_unit]
  rw [← Adjunction.homEquiv_unit]
  ext k
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [constAdj_homEquiv_apply, constAdj_homEquiv_apply, tsIso_app]
  erw [phiGmR_app_toSheafify, phiGm_app_toSheafify]
  apply Gm.unit_injective
  apply Units.ext
  rw [Gm.unit_map]
  erw [Gm.unit_betaGm]
  rw [unit_psiAppR, Gm.unit_psiApp, Units.coe_map, Units.coe_map]
  have hh : ((PreservesTerminal.iso (smallEtaleBaseChange g)).inv.left ≫
      pullback.fst (⊤_ SmallEtaleSite X).hom g) ≫ (⊤_ SmallEtaleSite X).hom =
        (⊤_ SmallEtaleSite Y).hom ≫ g := by
    have hc := pullback.condition (f := (⊤_ SmallEtaleSite X).hom) (g := g)
    rw [Category.assoc]
    erw [hc]
    have hw := MorphismProperty.Over.w (PreservesTerminal.iso (smallEtaleBaseChange g)).inv
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hw)
  have := toGammaR_semilinear s g c' ρ hgc _ hh
    ((Additive.toMul (zetaHomR N hζ k.down) : Rˣ) : R)
  change _ = toGamma c' (⊤_ SmallEtaleSite Y) ((Additive.toMul (zetaHom N hζ' k.down) : Lˣ) : L)
  rw [← zetaHomR_map N hζ ρ hζ', ← this, Scheme.Hom.comp_appTop]
  rfl

end Pullback

end WeilConjectures.HigherDirectImage.Curve
end

end
