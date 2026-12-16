-- Prove2me | Theorems.hex_15.hex_0c.Thm_OpenProblems_QEDM045Aux_short_arc_56_64
-- name    : OpenProblems.QEDM045Aux.short_arc_56_64
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:57:59.122509+00:00
-- url     : https://prove2.me/theorems/150c7140-4072-5a5c-865a-7c6f63069cd6
-- title:
--   Symmetric ABC short return, rectangles 56 to 64
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 56 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 64. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 8 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_56_64 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2356695696525561/281474976710656),(-4976602244046781/1125899906842624),(4915679869664785/562949953421312)]
    let inA : R3 := ![(1106436397171051/1208925819614629174706176),(-871702692911677/38685626227668133590597632),(-13030228594717/18889465931478580854784)]
    let inB : R3 := ![(-196115859333277/18889465931478580854784),(-7061521359470503/302231454903657293676544),(1947607743513473/151115727451828646838272)]
    let ix : R3 := ![(6751411463008880069611923730142187084360279465454993408/9060803542956287514474652863309672418263396393),(-8684282460302652434260641825700752615586706331369734144/15101339238260479190791088105516120697105660655),(-20036896457411550164901545156708666855609252328868151296/45304017714781437572373264316548362091316981965)]
    let dst : R3 := ![(18998197087967/2199023255552),(-2668060247765405/562949953421312),(2645228611633295/281474976710656)]
    let b0 : R3 := ![(1493327672179403/302231454903657293676544),(-5554766217996365/2417851639229258349412352),(-1940732334399847/604462909807314587353088)]
    let b1 : R3 := ![(-1493327672179403/302231454903657293676544),(-1940732334399847/604462909807314587353088),(-5554766217996365/2417851639229258349412352)]
    let mx : R3 := ![(813421191223222475915411921182426455403045637737116860416/8175549540509401300247234841422918970865211577339),(-666968208084747969947115401983123141086316898504176304128/8175549540509401300247234841422918970865211577339),(-272439183694790882194417119211860120574843854990098825216/2725183180169800433415744947140972990288403859113)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((1392242705533241031813/703687441776640000000) : ℝ) (1392243831433147874437/703687441776640000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
