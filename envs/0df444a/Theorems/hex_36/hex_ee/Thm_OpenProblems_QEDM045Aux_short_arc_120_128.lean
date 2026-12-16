-- Prove2me | Theorems.hex_36.hex_ee.Thm_OpenProblems_QEDM045Aux_short_arc_120_128
-- name    : OpenProblems.QEDM045Aux.short_arc_120_128
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:58:15.520763+00:00
-- url     : https://prove2.me/theorems/36ee4d70-586b-5eeb-9201-50f09920e8dc
-- title:
--   Symmetric ABC short return, rectangles 120 to 128
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 120 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 128. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 16 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_120_128 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(1031313783633167/70368744177664),(-3012709999018809/281474976710656),(4226399372839503/281474976710656)]
    let inA : R3 := ![(2799087280936993/1208925819614629174706176),(-8821011046758131/154742504910672534362390528),(-8438825122193507/4835703278458516698824704)]
    let inB : R3 := ![(-77521600096787/18889465931478580854784),(-5582622810463377/604462909807314587353088),(3079438229041571/604462909807314587353088)]
    let ix : R3 := ![(3415974023052142941139282520341947593002584430074415546368/11597828534983599908386820830174065551893905091141),(-2636362792205282528795467203202654661572298078560259670016/11597828534983599908386820830174065551893905091141),(-2027591361483969258402179089131210239075413289911367761920/11597828534983599908386820830174065551893905091141)]
    let dst : R3 := ![(2652839157010665/1125899906842624)+(4)*Real.pi,(3476234512995255/2251799813685248)+(-4)*Real.pi,(7013353389009475/2251799813685248)+(4)*Real.pi]
    let b0 : R3 := ![(3518400145354931/281474976710656000000000),(-6543738066638963/1125899906842624000000000),(-4572521526693703/562949953421312000000000)]
    let b1 : R3 := ![(-3518400145354931/1801439850948198400000000),(-4572521526693703/3602879701896396800000000),(-6543738066638963/7205759403792793600000000)]
    let mx : R3 := ![(18592358998672194186536725601781620750306770944000000000/472743923897766407709217346316139545827191290989),(-45734654441806367479821699642177228381632856064000000000/1418231771693299223127652038948418637481573872967),(-56044254156292002605652968852698406222318010368000000000/1418231771693299223127652038948418637481573872967)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/351843720888320000000) : ℝ) (696121915716556788781/351843720888320000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
