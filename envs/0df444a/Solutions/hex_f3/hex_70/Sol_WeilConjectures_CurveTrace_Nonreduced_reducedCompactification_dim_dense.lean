-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.reducedCompactification_dim_dense
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:29:59.456975+00:00
-- url     : https://prove2.me/submissions/c8224a5b-f908-41e6-8636-ee63d4dd8cda

import Mathlib
import Theorems.hex_fd.hex_a5.Thm_WeilConjectures_Etale_RfShriek_topologicalKrullDim_closure_le
import Theorems.hex_ed.hex_c9.Thm_WeilConjectures_CurveTrace_Nonreduced_curve_topologicalKrullDim_le_one
import Theorems.hex_a1.hex_46.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionInclusion_isHomeomorph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.reducedCompactification_dim_dense`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Topology Order
open WeilConjectures.Etale.RfShriek (topologicalKrullDim_closure_le)

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The reduced compactification of a curve has dimension at most one and contains it densely -/
theorem _root_.solution {k : Type} [Field k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p] (hdense : DenseRange j)
    (hCurve : (j ≫ p).HasRelativeDimension 1) :
    topologicalKrullDim (reduction P) ≤ 1 ∧ DenseRange (reducedOpenMap j) := by
  have hP := topologicalKrullDim_closure_le j p
  have hcl : closure (Set.range j.base) = Set.univ := hdense.closure_range
  rw [hcl, (Homeomorph.Set.univ P).isHomeomorph.topologicalKrullDim_eq] at hP
  have htop := hP.trans (curve_topologicalKrullDim_le_one (j ≫ p) hCurve)
  have hind := (reductionInclusion P).isClosedEmbedding.isEmbedding.isInducing
  have htopRed : topologicalKrullDim (reduction P) ≤ 1 :=
    hind.topologicalKrullDim_le.trans htop
  have hhomeo := reductionInclusion_isHomeomorph P
  have hdenseRed : DenseRange (reducedOpenMap j) := by
    change Dense (Set.range (pullback.snd j (reductionInclusion P)))
    rw [Scheme.Pullback.range_snd]
    exact hdense.preimage hhomeo.isOpenMap
  exact ⟨htopRed, hdenseRed⟩

end WeilConjectures.CurveTrace.Nonreduced
end

end
