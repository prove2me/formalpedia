-- Prove2me | Theorems.hex_1f.hex_59.Thm_OpenProblems_QEDM045Aux_long_arc_200_210
-- name    : OpenProblems.QEDM045Aux.long_arc_200_210
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:56:02.999486+00:00
-- url     : https://prove2.me/theorems/1f595521-45a6-53d7-aa47-40c0e062e8af
-- title:
--   Symmetric ABC long return, rectangles 200 to 210
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 200 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 210, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 21 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_200_210 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6043942477063981/281474976710656),(-5058521977078039/281474976710656),(6272239798029183/281474976710656)]
    let inA : R3 := ![(765276562022527/151115727451828646838272),(949707147196793/151115727451828646838272),(-6888328386397521/604462909807314587353088)]
    let inB : R3 := ![(-4539316005990595/2417851639229258349412352),(-6843211639857405/4835703278458516698824704),(-3491937419706701/77371252455336267181195264)]
    let ix : R3 := ![(-2667232008084207982592170613271118507256883348636696576/362505941806746765269486462624760414731725392259),(4511481902438315680559450972743875655830667278596177920/362505941806746765269486462624760414731725392259),(-30507797938060380938580775805408783595562554748368322560/362505941806746765269486462624760414731725392259)]
    let dst : R3 := ![(6752185521819741/281474976710656),(-2907900856781031/140737488355328),(5736727025650349/281474976710656)]
    let b0 : R3 := ![(6038370279916253/1208925819614629174706176),(4506608634723731/4835703278458516698824704),(3237940632263521/604462909807314587353088)]
    let b1 : R3 := ![(2538191951294329/9671406556917033397649408),(5541737591741769/4835703278458516698824704),(-1732941153437233/1208925819614629174706176)]
    let mx : R3 := ![(1238905464871984741384597307769944538911282155463257358336/10632436603558611410091457466564417885813189013231),(206430791487759486723070845584222339772476444850859802624/3544145534519537136697152488854805961937729671077),(721929559118716397451540001736101769839686495782431621120/10632436603558611410091457466564417885813189013231)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
