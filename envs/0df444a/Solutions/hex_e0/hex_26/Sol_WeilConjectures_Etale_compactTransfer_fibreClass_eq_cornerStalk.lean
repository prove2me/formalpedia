-- Prove2me | solution 1 for WeilConjectures.Etale.compactTransfer_fibreClass_eq_cornerStalk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:22.506521+00:00
-- url     : https://prove2.me/submissions/c6863275-845b-422c-beea-f0198e9689c9

import Mathlib
import Definitions.hex_1c.hex_e2.Def_WeilConjectures_PoincareDuality_TraceFKCurveLineFibreCornerHeavy
import Theorems.hex_ab.hex_ed.Thm_WeilConjectures_Etale_RSStrict_chartTransfer_aug
import Theorems.hex_c4.hex_48.Thm_WeilConjectures_Etale_RSStrict_higherFibreClass_transport
import Theorems.hex_6d.hex_63.Thm_WeilConjectures_Etale_affineLineHigherExcision_hom_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.compactTransfer_fibreClass_eq_cornerStalk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced

set_option backward.isDefEq.respectTransparency.types false in
open WeilConjectures WeilConjectures.Etale in

/-- The fibre class of a transferred class is the affine corner germ -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ : A →+* Ω)
    {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ P1 A) [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (u : U ⟶ Spec (.of (Polynomial A))) (hΓ : j ≫ p = u ≫ P1.ιU A) (ν : ℕ)
    [NeZero (ℓ ^ (ν + 1))] (z : (compactH j 2).obj ((CurveTr.Dsh ℓ U).obj ν)) :
    higherFibreClass (P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) 2 _
        (compactTransfer j p ((shriek (P1.ιU A)).obj ((CurveTr.Dsh ℓ (Spec (.of (Polynomial A)))).obj ν))
          ((compactH j 2).map (chartCoeff u (P1.ιU A) j p hΓ ((CurveTr.Lseq ℓ).obj ν)) z)) =
      curveGlobalFiniteCornerToAffineStalk ρ (ℓ ^ (ν + 1)) j p z := by
  let M := ZN.{0} (ℓ ^ (ν + 1))
  let ι := P1.ιU A
  let π := P1.π A
  let s := 𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)
  let E := (affineLineHigherExcision A).app M
  let F := (shriek ι).obj (const (Spec (.of (Polynomial A))) M)
  let G := const (P1 A) M
  let a : F ⟶ G := etaleAug ι M
  let z' := compactTransfer j p F ((compactH j 2).map (chartCoeff u ι j p hΓ M) z)
  let w := Sheaf.H.map (openFiniteConstTrace j p M) 2
    ((HFiniteEquiv p ((shriek j).obj (const U M)) 2).symm z)
  have hE : E.hom = (higherDirectImage π 2).map a :=
    WeilConjectures.Etale.affineLineHigherExcision_hom_app A M
  have htrans : Sheaf.H.map a 2 z' = w :=
    WeilConjectures.Etale.RSStrict.chartTransfer_aug u ι j p hΓ M z
  exact WeilConjectures.Etale.RSStrict.higherFibreClass_transport π s a E hE z' w htrans
end

end
