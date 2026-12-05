-- Prove2me | solution 1 for WeilConjectures.Etale.generatorTrace_connected_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:07:57.045336+00:00
-- url     : https://prove2.me/submissions/96966f04-0c8d-49f6-b83b-9893d3e5491c

import Mathlib
import Theorems.hex_04.hex_88.Thm_WeilConjectures_Etale_chartDatum_point_trace_isIso
import Theorems.hex_73.hex_ec.Thm_WeilConjectures_Etale_etale_connected_isOpenImmersion_of_dim_zero

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generatorTrace_connected_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- For a smooth scheme of dimension zero, the trace on a connected étale scheme is an isomorphism -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) [SmoothOfRelativeDimension 0 (j ≫ p)]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j (2 * 0)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (hchart : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K 0 j p ι) (ν : ℕ),
      tr ι ν = chartBaseTrace ℓ hℓ 0 j p hp ι D ν)
    {V : Scheme.{0}} (a : V ⟶ U) [Etale a] [ConnectedSpace V] (ν : ℕ) : IsIso (tr a ν) := by
  obtain ⟨hai, hiso⟩ := etale_connected_isOpenImmersion_of_dim_zero (j ≫ p) a
  have : IsIso (a ≫ j ≫ p) := hiso
  obtain ⟨D, hD⟩ := chartDatum_point_trace_isIso ℓ hℓ j p hp a
  rw [hchart a D ν]
  exact hD ν

end WeilConjectures.Etale
end

end
