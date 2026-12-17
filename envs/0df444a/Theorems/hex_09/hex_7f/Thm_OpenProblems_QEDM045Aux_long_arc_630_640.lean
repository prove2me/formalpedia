-- Prove2me | Theorems.hex_09.hex_7f.Thm_OpenProblems_QEDM045Aux_long_arc_630_640
-- name    : OpenProblems.QEDM045Aux.long_arc_630_640
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:01:49.543941+00:00
-- url     : https://prove2.me/theorems/097f567c-71ea-52a4-a1a0-d48daec2e513
-- title:
--   Symmetric ABC long return, rectangles 630 to 640
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 630 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 640, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 64 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_630_640 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(916722533063075/17592186044416),(-8597283165526583/140737488355328),(2286671457074081/35184372088832)]
    let inA : R3 := ![(1283581848378671/1208925819614629174706176),(-1634151781939867/9671406556917033397649408),(-8532335587477863/9671406556917033397649408)]
    let inB : R3 := ![(-2506519427637915/604462909807314587353088),(-5530416752903887/604462909807314587353088),(2732216713127971/302231454903657293676544)]
    let ix : R3 := ![(1021571028182776287474220687382561805553762627572635533312/1617500218630986676377398700323831127445456956697),(-891134792949821565797578765224557626991941753119931629568/1617500218630986676377398700323831127445456956697),(-433303688502501388340244983618373613511844539345464721408/1617500218630986676377398700323831127445456956697)]
    let dst : R3 := ![(462870358333811/8796093022208),(-2156394361920929/35184372088832),(2320312767279605/35184372088832)]
    let b0 : R3 := ![(8991257350962765/1208925819614629174706176),(-8345658859160115/2417851639229258349412352),(-5833270741736565/1208925819614629174706176)]
    let b1 : R3 := ![(-1987117414746567/604462909807314587353088),(-5148254700303191/2417851639229258349412352),(-1853295904995687/1208925819614629174706176)]
    let mx : R3 := ![(135198973523215706251679675090829370751689761248713375744/2044170492747340920166595941336932002283091584585),(-36949694025841459574548674688339395360085088103496155136/681390164249113640055531980445644000761030528195),(-135959300883101966036549359420446835845794394395729985536/2044170492747340920166595941336932002283091584585)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
