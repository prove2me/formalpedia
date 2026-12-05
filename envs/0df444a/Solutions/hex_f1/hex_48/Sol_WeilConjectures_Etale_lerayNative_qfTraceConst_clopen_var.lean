-- Prove2me | solution 1 for WeilConjectures.Etale.lerayNative_qfTraceConst_clopen_var
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T08:07:15.422988+00:00
-- url     : https://prove2.me/submissions/b8ef102f-212f-47d3-bd1e-5287bbce8fe7

import Mathlib
import Theorems.hex_29.hex_91.Thm_WeilConjectures_Etale_lerayNative_qfTraceConst_clopen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayNative_qfTraceConst_clopen_var`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 3) in degree zero for finite models with open and closed sections, inner model arbitrary -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X' X T P Q : Scheme.{0}} (w : T ⟶ Spec (.of K))
    (j : X' ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ T) [IsFinite p]
    (k : X ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k] (q : Q ⟶ T) [IsFinite q]
    {f : X' ⟶ X} [Flat f] [LocallyOfFinitePresentation f] (c : Model f) [IsClosedImmersion c.j] [IsFinite c.p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] [Flat (k ≫ q)] [LocallyOfFinitePresentation (k ≫ q)]
    [Flat (c.j ≫ c.p)] [LocallyOfFinitePresentation (c.j ≫ c.p)]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X'] [IsLocallyNoetherian T] [IsLocallyNoetherian X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K c.p)
    (hrk : LocallyProjective K (c.p ≫ k)) (hp₀ : LocallyProjective K ((c.p ≫ k) ≫ q))
    (h : j ≫ p = ((c.j ≫ c.p) ≫ k) ≫ q)
    (hd : ∀ s : T, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ))
    (he : ∀ y : X, topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(X, ⊤))) (hS : IsUnit (ℓ : Γ(T, ⊤)))
    [∀ x, ((lerayShriekAb c.j c.p).obj ((CurveTr.Dsh ℓ X' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ)] (ν : ℕ) :
    (lerayNativeLevelsNatIso w j p k q c.j c.p hp hq hr h 0 0 ℓ hd he hY hS).hom.app ν ≫
      (RfShriek.higher k q (2 * 0)).map
        (qfTraceLevelZero ℓ c.j c.p (2 * 0) rfl ν) ≫
      qfTraceLevelZero ℓ k q (2 * 0) rfl ν =
    qfTraceLevelZero ℓ j p (2 * (0 + 0)) rfl ν := by
  rw [show c.proper_p = IsProper.instOfIsFinite c.p from rfl]
  exact lerayNative_qfTraceConst_clopen ℓ w j p k q c.j c.p hp hq hr hrk hp₀ h hd he hY hS ν

end WeilConjectures.Etale
end

end
