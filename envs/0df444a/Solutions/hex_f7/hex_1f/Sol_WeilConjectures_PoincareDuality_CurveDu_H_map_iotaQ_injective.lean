-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.CurveDu.H_map_iotaQ_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:52:22.608703+00:00
-- url     : https://prove2.me/submissions/cccba999-0bfb-4e5e-879c-9f7f064330c8

import Mathlib
import Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux
import Definitions.hex_af.hex_30.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy1
import Definitions.hex_3d.hex_08.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy2
import Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.CurveDu.H_map_iotaQ_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveDu

open WeilConjectures.Etale WeilConjectures.PoincareDuality.ExtQ WeilConjectures.PoincareDuality.CurveTr

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

/-- Degree-two cohomology of finite and divisible coefficients -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Function.Injective (Sheaf.H.map (ιX ℓ Cb ν) 2) := by
  obtain ⟨ζ, hζ, hζℓ⟩ := exists_compatible_roots K hℓ
  have := isNoetherian_curve c
  haveI := preserves_H ℓ Cb 2
  let hH := isColimitOfPreserves (Hq Cb 2) (isColimitQSh ℓ Cb)
  let E := hH.coconePointsIsoOfNatIso (isColimitQ ℓ) (wIso c hℓ hζ hζℓ)
  have key := hH.comp_coconePointsIsoOfNatIso_hom (isColimitQ ℓ) (wIso c hℓ hζ hζℓ) ν
  have hinjQ : Function.Injective (iotaQ ℓ ν) :=
    (AddCommGrpCat.mono_iff_injective _).1 (SQ_mono ℓ ν)
  intro a b hab
  have e := ConcreteCategory.congr_hom key a
  have e' := ConcreteCategory.congr_hom key b
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e e'
  have h2 : (wIso c hℓ hζ hζℓ).hom.app ν a = (wIso c hℓ hζ hζℓ).hom.app ν b := by
    apply hinjQ
    exact e.symm.trans ((congrArg (fun z ↦ E.hom z) hab).trans e')
  have h3 : eL c hℓ hζ ν a = eL c hℓ hζ ν b := h2
  exact (eL c hℓ hζ ν).injective h3

end WeilConjectures.PoincareDuality.CurveDu
end

end
