-- Prove2me | Theorems.hex_3d.hex_3c.Thm_OpenProblems_QEDM045Aux_long_arc_260_270
-- name    : OpenProblems.QEDM045Aux.long_arc_260_270
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:58:28.004477+00:00
-- url     : https://prove2.me/theorems/3d3c6723-a001-5df1-a4fe-a9b033f5e9f1
-- title:
--   Symmetric ABC long return, rectangles 260 to 270
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 260 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 270, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 27 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_260_270 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(7756793620189723/281474976710656),(-840631215928723/35184372088832),(4010607686383341/140737488355328)]
    let inA : R3 := ![(1108178772014499/151115727451828646838272),(-2502618522147517/1208925819614629174706176),(-8924066805359863/1208925819614629174706176)]
    let inB : R3 := ![(-544664781002533/151115727451828646838272),(-8845407902427871/4835703278458516698824704),(-5288389106803297/4835703278458516698824704)]
    let ix : R3 := ![(23856990891508375014511630700092601407921081890803548160/552426937430502464095338826253173958545265849899),(-19746816322625699065672529426673559121446135742970462208/552426937430502464095338826253173958545265849899),(-45598263856857112382827667607413713476564693306977550336/552426937430502464095338826253173958545265849899)]
    let dst : R3 := ![(8186513622068883/281474976710656),(-902935938320691/35184372088832),(3888232280656203/140737488355328)]
    let b0 : R3 := ![(5938857998211581/1208925819614629174706176),(711773075130181/151115727451828646838272),(7257960166930873/309485009821345068724781056)]
    let b1 : R3 := ![(-3334242713071151/4835703278458516698824704),(4646600655865793/618970019642690137449562112),(-516733385403241/604462909807314587353088)]
    let mx : R3 := ![(186269176382956444155774667175344338145627758334560633356288/2302091743350093973142959834466283132372177476383947),(295216621044667183283834425447354988180852749370382308343808/2302091743350093973142959834466283132372177476383947),(-49215404172741644840719263841598473213234581765965070991360/767363914450031324380986611488761044124059158794649)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
