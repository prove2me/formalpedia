-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.mobius_complex_cross_ratio_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:15:18.122452+00:00
-- url     : https://prove2.me/submissions/e9641ca9-17af-4b7f-993b-f5a834ab1eca

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution
    (α β γ δ z1 z2 z3 z4 : Int × Int) :
    let Δ := csub (cmul α δ) (cmul β γ);
    let mdiff := fun u v : Int × Int =>
      csub (cmul (cadd (cmul α u) β) (cadd (cmul γ v) δ))
           (cmul (cadd (cmul α v) β) (cadd (cmul γ u) δ));
    mdiff z1 z2 = cmul Δ (csub z1 z2) ∧
    cmul (mdiff z1 z3) (mdiff z2 z4) = cmul (cmul Δ Δ) (cmul (csub z1 z3) (csub z2 z4)) ∧
    cmul (mdiff z1 z4) (mdiff z2 z3) = cmul (cmul Δ Δ) (cmul (csub z1 z4) (csub z2 z3)) := by
  dsimp only
  have hdiff : ∀ (u v : Int × Int),
      csub (cmul (cadd (cmul α u) β) (cadd (cmul γ v) δ))
           (cmul (cadd (cmul α v) β) (cadd (cmul γ u) δ))
      = cmul (csub (cmul α δ) (cmul β γ)) (csub u v) := by
    rintro ⟨u1, u2⟩ ⟨v1, v2⟩
    rcases α with ⟨ar, ai⟩; rcases β with ⟨br, bi⟩; rcases γ with ⟨cr, ci⟩; rcases δ with ⟨dr, di⟩
    dsimp only [cadd, csub, cmul]
    exact Prod.ext (by grind) (by grind)
  have hmul_sq : ∀ (D p q : Int × Int),
      cmul (cmul D p) (cmul D q) = cmul (cmul D D) (cmul p q) := by
    rintro ⟨d1, d2⟩ ⟨p1, p2⟩ ⟨q1, q2⟩
    dsimp only [cmul]
    exact Prod.ext (by grind) (by grind)
  refine ⟨hdiff z1 z2, ?_, ?_⟩
  · rw [hdiff z1 z3, hdiff z2 z4, hmul_sq]
  · rw [hdiff z1 z4, hdiff z2 z3, hmul_sq]
