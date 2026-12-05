-- Prove2me | solution 1 for WeilConjectures.Etale.chartBaseTraces
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:34:36.289941+00:00
-- url     : https://prove2.me/submissions/dfe780ef-daa0-4132-a7bc-df920def9363

import Mathlib
import Theorems.hex_6f.hex_e8.Thm_WeilConjectures_Etale_chartBaseTrace_indep
import Theorems.hex_64.hex_f0.Thm_WeilConjectures_Etale_chartBaseTrace_levels
import Theorems.hex_e3.hex_a0.Thm_WeilConjectures_Etale_chartDatum_cover
import Theorems.hex_9d.hex_8d.Thm_WeilConjectures_Etale_chartDatum_restrict_nonempty

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartBaseTraces`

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
open WeilConjectures.TraceFormula.Assembly (iotaLam)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Base traces given by the charts -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)] :
    ∃ T : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι], Nonempty (ChartDatum K d j p ι) → ∀ ν : ℕ,
        (compactH j (2 * d)).obj ((shriek ι).obj (const W (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν,
      (∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) (b : W' ⟶ W) [IsOpenImmersion ι] [IsOpenImmersion b],
        Nonempty (ChartDatum K d j p ι) → Nonempty (ChartDatum K d j p (b ≫ ι))) ∧
      (∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : Nonempty (ChartDatum K d j p ι)) (ν : ℕ),
        (compactH j (2 * d)).map ((shriek ι).map ((Const W).map (iotaLam.{0} ℓ ν))) ≫ T ι hι (ν + 1) =
          T ι hι ν ≫ iotaLam.{0} ℓ ν) ∧
      (∀ x : U, ∃ (W : Scheme.{0}) (ι : W ⟶ U), IsOpenImmersion ι ∧ Nonempty (ChartDatum K d j p ι) ∧
        x ∈ Set.range ι.base) ∧
      (∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ),
        T ι ⟨D⟩ ν = chartBaseTrace ℓ hℓ d j p hp ι D ν) :=
  ⟨fun _ ι _ hι ν => chartBaseTrace ℓ hℓ d j p hp ι hι.some ν,
    fun _ _ ι b _ _ hι => chartDatum_restrict_nonempty K d j p ι b hι,
    fun _ ι _ hι ν => chartBaseTrace_levels ℓ hℓ d j p hp ι hι.some ν,
    fun x => chartDatum_cover K d j p x,
    fun _ ι _ D ν => chartBaseTrace_indep ℓ hℓ d j p hp ι _ D ν⟩

end WeilConjectures.Etale
end

end
