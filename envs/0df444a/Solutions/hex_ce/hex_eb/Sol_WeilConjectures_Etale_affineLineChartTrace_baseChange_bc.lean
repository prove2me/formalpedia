-- Prove2me | solution 1 for WeilConjectures.Etale.affineLineChartTrace_baseChange_bc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:57:53.005863+00:00
-- url     : https://prove2.me/submissions/ef73ffdc-4975-4fec-94b8-595ddd3918bf

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
import Theorems.hex_06.hex_45.Thm_WeilConjectures_Etale_affineLineChartTrace_baseChange_chartTraceZ_vars

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineLineChartTrace_baseChange_bc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.Etale.TorsionColim (zmodAb)

namespace WeilConjectures.Etale

set_option Elab.async false

set_option backward.isDefEq.respectTransparency.types false in

/-- Chart traces are compatible with base change to a stage -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) {B A' : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : B →+* A')
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e]
    [TopologicalSpace.NoetherianSpace W] [TopologicalSpace.NoetherianSpace (bcW D e φ)]
    (u : W ⟶ Spec (.of (Polynomial B))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p] [IsProper D.f]
    (fac : e ≫ D.f = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))
    (hf : LocallyProjective K D.f)
    (u' : bcW D e φ ⟶ Spec (.of (Polynomial A'))) [Flat u'] [LocallyOfFinitePresentation u']
    (c' : Model u') [IsFinite c'.p] [IsProper (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ)))]
    (fac' : bcE D e φ ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom φ)) =
      u' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A' →+* Polynomial A')))
    (hf' : LocallyProjective K (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))))
    {vPc : c'.P ⟶ c.P} {g' : P1 A' ⟶ P1 B}
    {uA : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial B))}
    (hJc : IsPullback (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ)))) c'.j c.j vPc)
    (hPc : IsPullback vPc c'.p c.p uA)
    (hJ : IsPullback uA (P1.ιU A') (P1.ιU B) g')
    (hP : IsPullback g' (P1.π A') (P1.π B) (Spec.map (CommRingCat.ofHom φ)))
    (ν : ℕ) {ζ : B} {ζ' : A'} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    (hζ' : ζ' ^ (ℓ ^ (ν + 1)) = 1)
    (hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ' ^ k - 1))
    (hroot : φ ζ = ζ') (E : zmodAb.{0} (ℓ ^ (ν + 1)) ≅ (WeilConjectures.PoincareDuality.CurveTr.Lseq ℓ).obj ν) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        (chartTraceZ ℓ K hℓ B u c e D.f fac hf ν hζ hu E) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ)) (zmodAb (ℓ ^ (ν + 1)))).hom =
      (higherShriekBaseChange e D.f (bcE D e φ) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ)))
          (IsPullback.of_hasPullback e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ))))
          (IsPullback.of_hasPullback D.f (Spec.map (CommRingCat.ofHom φ))) 2).app
          (const W (zmodAb (ℓ ^ (ν + 1)))) ≫
        (RfShriek.higher (bcE D e φ) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))) 2).map
          (constIso (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ))))
            (zmodAb (ℓ ^ (ν + 1)))).hom ≫
        chartTraceZ ℓ K hℓ A' u' c' (bcE D e φ) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))) fac'
          hf' ν hζ' hu' E :=
  (by
    have hk := (affineLineChartTrace_baseChange_chartTraceZ_vars ℓ K hℓ φ u c e D.f fac hf u' c' (bcE D e φ)
    (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))) fac' hf' hJc hPc hJ hP
    (IsPullback.of_hasPullback e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ))))
    (IsPullback.of_hasPullback D.f (Spec.map (CommRingCat.ofHom φ))) ν hζ hu hζ' hu' hroot E)
    exact hk)

end WeilConjectures.Etale
end

end
