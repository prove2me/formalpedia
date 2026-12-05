-- Prove2me | solution 1 for WeilConjectures.Etale.nativeCorner_fibreClass
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T23:04:21.179615+00:00
-- url     : https://prove2.me/submissions/11ad917a-9039-41b0-bedc-f311872a0a2b

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Theorems.hex_e8.hex_22.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_kappa_higherGlobalSection
import Theorems.hex_c5.hex_7c.Thm_WeilConjectures_Etale_nativeCorner_exchange_eq_kappa

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nativeCorner_fibreClass`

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
open WeilConjectures.CurveTrace.Nonreduced (higherFibreClass)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre reading of the Leray corner for a finite model over the projective line -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (A : Type) [CommRing A]
    [Algebra K A] (ℓ : ℕ) [Fact ℓ.Prime] {U M P : Scheme.{0}} [TopologicalSpace.NoetherianSpace U]
    (i : U ⟶ M) [IsOpenImmersion i] [QuasiCompact i] (t : M ⟶ P) [IsOpenImmersion t] (p : P ⟶ P1 A) [IsFinite p]
    (hpP : LocallyProjective K p) (r : M ⟶ Spec (.of (Polynomial A))) [IsFinite r] (hA : IsPullback t r p (P1.ιU A))
    [LocallyOfFiniteType ((p ≫ P1.π A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (Polynomial A)))]
    (hp : LocallyProjective K (p ≫ P1.π A)) (hπ : LocallyProjective K (P1.π A)) (hr : LocallyProjective K r)
    (hfac : (i ≫ t) ≫ (p ≫ P1.π A) = ((i ≫ r) ≫ P1.ιU A) ≫ P1.π A)
    (hd : ∀ s : Spec (.of A), topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s}) ≤ 1)
    (he : ∀ y : Spec (.of (Polynomial A)), topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(Spec (.of (Polynomial A)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤))) (ν : ℕ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (y : ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν)).H 2) :
    (Scheme.pointSmallEtale s).sheafFiber.map
        ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) (i ≫ t) (p ≫ P1.π A) (P1.ιU A)
          (P1.π A) i r hp hπ hr hfac 1 0 ℓ hd he hY hS).hom.app ν ≫
        (higherDirectImage (P1.π A) (2 * 1)).map
          ((sq10Exchange i t r p (P1.ιU A) hA).app ((CurveTr.Dsh ℓ U).obj ν)))
        (higherFibreClass (p ≫ P1.π A) s 2 _ y) =
      higherFibreClass (P1.π A) s 2 _ ((HFiniteEquiv p ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν)) 2).symm y) := by
  have h10 := nativeCorner_exchange_eq_kappa A ℓ i t p hpP r hA hp hπ hr hfac hd he hY hS ν
  dsimp only at h10
  rw [h10]
  have hk := nativeFinite_kappa_higherGlobalSection p (P1.π A)
    (injectiveResolution ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν))) y
  dsimp only at hk
  unfold higherFibreClass
  refine (ConcreteCategory.congr_hom ((Scheme.pointSmallEtale s).toPresheafFiber_naturality (A := Ab.{1}) _ _ _) _).trans ?_
  exact congrArg _ hk

end WeilConjectures.Etale
end

end
