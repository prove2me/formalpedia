-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:15:59.232789+00:00
-- url     : https://prove2.me/submissions/f36bbd9b-5204-4c32-abe0-304dfeff9774

import Mathlib
import Definitions.hex_33.hex_5b.Def_WeilConjectures_Etale_LerayIndependentNatIsoBaseChangeDefsHeavy
import Theorems.hex_4b.hex_5a.Thm_WeilConjectures_Etale_indep_baseChange_models
import Theorems.hex_4f.hex_e0.Thm_WeilConjectures_Etale_lerayCompactificationGraph_baseChange

attribute [local instance] WeilConjectures.Etale.bc5e7ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayIndependentNatIso lerayCompactificationGraph)

open private WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id from Definitions.hex_37.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {K : Type} [Field K] [PerfectField K] {X P Q S X' P' Q' S' : Scheme.{0}}
  (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
  (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
  [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X]
  (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
  (w' : S' ⟶ Spec (.of K)) (j' : X' ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ S') [IsProper p']
  (k' : X' ⟶ Q') [IsOpenImmersion k'] (q' : Q' ⟶ S') [IsProper q']
  [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')] [TopologicalSpace.NoetherianSpace X']
  (hp' : LocallyProjective K p') (hq' : LocallyProjective K q') (h' : j' ≫ p' = k' ≫ q')
  {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {v : S' ⟶ S}
  (hj : IsPullback vX j' j vP) (hk : IsPullback vX k' k vQ) (wP : vP ≫ p = p' ≫ v) (wQ : vQ ≫ q = q' ≫ v)
  {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX)))

/-- The change-of-model isomorphism commutes with base change -/
theorem _root_.solution
    (I : E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb k q)
    (hI : I = lerayIndependentNatIso w j p k q hp hq h E hE)
    (I' : (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb j' p' ≅
      (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb k' q')
    (hI' : I' = lerayIndependentNatIso w' j' p' k' q' hp' hq' h'
      (E ⋙ pullPlus (smallEtalePullback vX)) hE') (x : D) :
    (pullPlus (smallEtalePullback v)).map (I.hom.app x) ≫ (lerayShriekBaseChange hk wQ).app (E.obj x) =
      (lerayShriekBaseChange hj wP).app (E.obj x) ≫ I'.hom.app x := by
  have h₀ : j ≫ p = ((𝟙 X) ≫ k) ≫ q := by simpa only [Category.id_comp] using h
  have h₀' : j' ≫ p' = ((𝟙 X') ≫ k') ≫ q' := by simpa only [Category.id_comp] using h'
  have hk₀ : vX ≫ ((𝟙 X) ≫ k) = ((𝟙 X') ≫ k') ≫ vQ := by
    simpa only [Category.id_comp] using hk.w
  obtain ⟨vT, ha, hb, hu⟩ := lerayCompactificationGraph_baseChange w j p k q (𝟙 X) hp hq h₀
    w' j' p' k' q' (𝟙 X') hp' hq' h₀' hj hk₀ wP wQ
  exact indep_baseChange_models (j := j) (p := p) (k := k) (q := q) (j' := j') (p' := p') (k' := k')
    (q' := q') (hj := hj) (hk := hk) (wP := wP) (wQ := wQ) (E := E) (hE := hE) (hE' := hE')
    (ha := (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).leftProjective) (hb := (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).rightProjective) (Ha := (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).leftSquare)
    (Hb := WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id w j p k q hp hq h₀)
    (hab := (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).overBase)
    (ha' := (lerayCompactificationGraph w' j' p' k' q' (𝟙 X') hp' hq' h₀').leftProjective) (hb' := (lerayCompactificationGraph w' j' p' k' q' (𝟙 X') hp' hq' h₀').rightProjective) (Ha' := (lerayCompactificationGraph w' j' p' k' q' (𝟙 X') hp' hq' h₀').leftSquare)
    (Hb' := WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id w' j' p' k' q' hp' hq' h₀')
    (hab' := (lerayCompactificationGraph w' j' p' k' q' (𝟙 X') hp' hq' h₀').overBase) (hva := ha) (hvb := hb) (hu := hu)
    (I := I) (I' := I')
    (hI := hI.trans (lerayIndependentNatIso_eq w j p k q hp hq h E hE h₀))
    (hI' := hI'.trans (lerayIndependentNatIso_eq w' j' p' k' q' hp' hq' h' _ hE' h₀')) (x := x)

end WeilConjectures.Etale
end

end
