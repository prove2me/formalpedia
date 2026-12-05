-- Prove2me | solution 1 for WeilConjectures.Etale.finiteChart_traceSplit_constLevels
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:37.940724+00:00
-- url     : https://prove2.me/submissions/6a6e2cea-1c16-44bf-973e-7ef166807b23

import Mathlib
import Definitions.hex_0d.hex_ae.Def_WeilConjectures_Etale_O4e8mtiotaHeavy1
import Definitions.hex_3b.hex_7a.Def_WeilConjectures_Etale_O4e8mtiotaHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteChart_traceSplit_constLevels`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option Elab.async false

set_option backward.isDefEq.respectTransparency.types false in

/-- Passing the trace splitting from native levels to $\Lambda_\nu$ -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) (ν : ℕ)
    {W W' : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (D : ChartDatum K d (𝟙 X) g ι) (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    [TopologicalSpace.NoetherianSpace W']
    (a' : Model (b ≫ D.u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    (hu : D.u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ g)
    (fac'' : (𝟙 W' ≫ ι') ≫ g = (𝟙 W' ≫ b) ≫ ι ≫ g) (afac : a'.j ≫ a'.p = (𝟙 W' ≫ b) ≫ D.u)
    (C₀ : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν)) ⟶
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj ((shriek ι).obj ((RfShriek.higher (𝟙 W') b 0).obj ((CurveTr.Dsh ℓ W').obj ν)))) :
    C₀ ≫ o4e8Qι d ι b ((CurveTr.Lseq ℓ).obj ν) ≫ o4e8mtι ℓ hℓ d g hproj ι D hu ν =
      o4e8mtι' ℓ hℓ d g hproj ι D ι' b a' ha' hu fac'' afac ν →
    C₀ ≫ o4e8Qι d ι b (Lam.{0} ℓ ν) ≫ o4e8mtι ℓ hℓ d g hproj ι D hu ν =
      o4e8mtι' ℓ hℓ d g hproj ι D ι' b a' ha' hu fac'' afac ν := by
  intro hK₀
  have hk := hK₀
  exact hk

end WeilConjectures.Etale
end

end
