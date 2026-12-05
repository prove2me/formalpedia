-- Prove2me | solution 1 for WeilConjectures.Etale.sq10Exchange_chartCoeff_supportedTrace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:47.459545+00:00
-- url     : https://prove2.me/submissions/dab6662b-cf4f-464c-b97f-7330a49debe6

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Theorems.hex_c9.hex_1a.Thm_WeilConjectures_PoincareDuality_TraceFK_shriekCounit_mono
import Theorems.hex_a6.hex_a9.Thm_WeilConjectures_Etale_sq10Exchange_openFiniteTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.sq10Exchange_chartCoeff_supportedTrace`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TraceFlat (supportedTrace)
open WeilConjectures.CurveTrace.Nonreduced (chartCoeff)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

private theorem rs_unit_etaleAug {Y Q : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] (B : Ab.{1}) :
    (shriekAdj k).unit.app (const Y B) ≫ (restrIsoPullback k).hom.app ((shriek k).obj (const Y B)) ≫
        (smallEtalePullback k).map (etaleAug k B) = (constIso k B).inv := by
  unfold etaleAug
  simp only [Functor.map_comp]
  rw [← (restrIsoPullback k).hom.naturality_assoc, ← (restrIsoPullback k).hom.naturality]
  refine ((shriekAdj k).unit_naturality_assoc _ _).trans ?_
  refine (congrArg (fun φ ↦ ((restrIsoPullback k).app (const Q B) ≪≫ constIso k B).inv ≫ φ)
    ((shriekAdj k).right_triangle_components_assoc _ _)).trans ?_
  simp

set_option backward.isDefEq.respectTransparency.types false in

private theorem rs_coeff_core {X A P : Scheme.{0}} (u : X ⟶ A) (ι : A ⟶ P) [IsOpenImmersion ι] (g : X ⟶ P)
    (hg : u ≫ ι = g) (B : Ab.{1}) :
    ((constIso u B).inv ≫
      (smallEtalePullback u).map ((shriekAdj ι).unit.app (const A B) ≫
        (restrIsoPullback ι).hom.app ((shriek ι).obj (const A B))) ≫
      (smallEtalePullbackComp u ι).inv.app ((shriek ι).obj (const A B)) ≫
      eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj ((shriek ι).obj (const A B))) hg)) ≫
      (smallEtalePullback g).map (etaleAug ι B) = (constIso g B).inv := by
  subst hg
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  rw [← (smallEtalePullbackComp u ι).inv.naturality, Functor.comp_map, ← Functor.map_comp_assoc,
    Category.assoc, rs_unit_etaleAug, ← reassoc_of% (constIso_comp_inv ι u B), Iso.hom_inv_id_app,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in

private theorem chartCoeff_etaleAug {X Γ A P : Scheme.{0}} (u : X ⟶ A) (ι : A ⟶ P) [IsOpenImmersion ι]
    (j : X ⟶ Γ) (p : Γ ⟶ P) (h : j ≫ p = u ≫ ι) (B : Ab.{1}) :
    chartCoeff u ι j p h B ≫ (smallEtalePullback (j ≫ p)).map (etaleAug ι B) = (constIso (j ≫ p) B).inv :=
  rs_coeff_core u ι (j ≫ p) h.symm B

set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero trace and supported trace of a global finite model -/
theorem _root_.solution {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ Y) [IsFinite r] (p : P ⟶ Q) [IsFinite p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k)
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)]
    [Flat ((i ≫ t) ≫ p)] [LocallyOfFinitePresentation ((i ≫ t) ≫ p)]
    (h : (i ≫ t) ≫ p = (i ≫ r) ≫ k) (B : Ab.{1}) :
    (sq10Exchange i t r p k H).app (const U B) ≫
        (smallEtalePushforward p).map ((shriek (i ≫ t)).map (chartCoeff (i ≫ r) k (i ≫ t) p h B)) ≫
        (supportedTrace (i ≫ t) p).app ((shriek k).obj (const Y B)) =
      (shriek k).map ((qfTraceConst (openFiniteModel i r)).app B) := by
  have : Mono (etaleAug k B) := by
    unfold etaleAug
    have := shriekCounit_mono k (const Q B)
    infer_instance
  rw [← cancel_mono (etaleAug k B), ← sq10Exchange_openFiniteTrace i t r p k H B, Category.assoc,
    Category.assoc]
  refine congrArg (fun φ ↦ (sq10Exchange i t r p k H).app (const U B) ≫ φ) ?_
  have hn := (supportedTrace (i ≫ t) p).naturality (etaleAug k B)
  simp only [Functor.id_map, Functor.comp_map] at hn
  rw [← hn, ← Functor.map_comp_assoc, ← Functor.map_comp, chartCoeff_etaleAug]
  rfl

end WeilConjectures.Etale
end

end
