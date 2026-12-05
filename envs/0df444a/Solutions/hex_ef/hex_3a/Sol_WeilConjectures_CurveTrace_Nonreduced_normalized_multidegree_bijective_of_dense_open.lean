-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.normalized_multidegree_bijective_of_dense_open
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:50.843113+00:00
-- url     : https://prove2.me/submissions/c74c8cba-9c89-4e35-b96e-db0c4ba68baf

import Mathlib
import Theorems.hex_cb.hex_81.Thm_WeilConjectures_Etale_CurveCd_isFinite_of_proper_dimZero
import Theorems.hex_7c.hex_5b.Thm_WeilConjectures_Etale_CurveCd_topologicalKrullDim_le_zero_of_range
import Theorems.hex_49.hex_f6.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_beta_mono
import Theorems.hex_2b.hex_fd.Thm_WeilConjectures_CurveTrace_Nonreduced_normalized_multidegree_bijective_of_finite_closed
import Theorems.hex_f3.hex_70.Thm_WeilConjectures_CurveTrace_Nonreduced_reducedCompactification_dim_dense

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.normalized_multidegree_bijective_of_dense_open`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.CurveCd

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The multidegree is bijective when the comparison is an isomorphism on a dense open subset -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    [IsOpenImmersion j] {p : P ⟶ Spec (.of k)} [IsProper p]
    (N : NormalizedComponents j p) [Fintype (irreducibleComponents X)]
    (hDense : DenseRange j) (hCurve : (j ≫ p).HasRelativeDimension 1)
    (U : (reduction P).Opens) (hU : Dense (U : Set (reduction P)))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (h : IsIso ((restr U.ι).map (biproduct.lift (fun a => betaMu (N.map a) n)))) :
    Function.Bijective (AddMonoidHom.pi (fun a => componentDegree N n hn a)) := by
  let Y := reduction P
  let b := reductionInclusion P ≫ p
  have : IsProper b := inferInstanceAs (IsProper (reductionInclusion P ≫ p))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := {}
  let C : TopologicalSpace.Closeds Y := ⟨(U : Set Y)ᶜ, U.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hr : Set.range i = (U : Set Y)ᶜ := by
    change Set.range I.subschemeι.base = _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hdim := (reducedCompactification_dim_dense j p hDense hCurve).1
  have hC : topologicalKrullDim I.subscheme ≤ 0 :=
    topologicalKrullDim_le_zero_of_range i hdim U.isOpen hU hr
  have : IsFinite (i ≫ b) := isFinite_of_proper_dimZero _ hC
  have hCompl : openCompl i = U := by
    apply TopologicalSpace.Opens.ext
    change (Set.range i)ᶜ = (U : Set Y)
    rw [hr, compl_compl]
  have hIso : IsIso ((restr (jCompl i)).map (biproduct.lift (fun a => betaMu (N.map a) n))) := by
    change IsIso ((restr (openCompl i).ι).map _)
    rw [hCompl]
    exact h
  have : Mono (biproduct.lift (fun a => betaMu (N.map a) n)) :=
    normalizedComponents_beta_mono N hDense n hn
  exact normalized_multidegree_bijective_of_finite_closed N i n hn hIso

end WeilConjectures.CurveTrace.Nonreduced
end

end
