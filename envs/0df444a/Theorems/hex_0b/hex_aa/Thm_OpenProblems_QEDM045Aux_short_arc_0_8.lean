-- Prove2me | Theorems.hex_0b.hex_aa.Thm_OpenProblems_QEDM045Aux_short_arc_0_8
-- name    : OpenProblems.QEDM045Aux.short_arc_0_8
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:57:59.997609+00:00
-- url     : https://prove2.me/theorems/0baa05bb-671a-5a20-a13c-c4824809a8dc
-- title:
--   Symmetric ABC short return, rectangles 0 to 8
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 0 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 8. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 1 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_0_8 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2652839157010665/1125899906842624),(3476234512995255/2251799813685248),(7013353389009475/2251799813685248)]
    let inA : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
    let inB : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
    let ix : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
    let dst : R3 := ![(2953133279947539/1125899906842624),(988562549294023/1125899906842624),(3866194945988753/1125899906842624)]
    let b0 : R3 := ![(77521600096787/18889465931478580854784),(3079438229041571/604462909807314587353088),(-5582622810463377/604462909807314587353088)]
    let b1 : R3 := ![(-2799087280936993/1208925819614629174706176),(-8438825122193507/4835703278458516698824704),(-8821011046758131/154742504910672534362390528)]
    let mx : R3 := ![(-104868828099858513792591693027220483524097911623254016000/11597828534983601135246821988771730779321599647173),(178462861898983480174227772247894029103935680591383494656/11597828534983601135246821988771730779321599647173),(-1203921388179036966767404392922452114663881545845072461824/11597828534983601135246821988771730779321599647173)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/351843720888320000000) : ℝ) (696121915716556788781/351843720888320000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
