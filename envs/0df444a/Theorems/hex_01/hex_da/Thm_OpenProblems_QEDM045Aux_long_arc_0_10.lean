-- Prove2me | Theorems.hex_01.hex_da.Thm_OpenProblems_QEDM045Aux_long_arc_0_10
-- name    : OpenProblems.QEDM045Aux.long_arc_0_10
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:02:36.478803+00:00
-- url     : https://prove2.me/theorems/01da1316-c19a-59cf-a548-ac311f156743
-- title:
--   Symmetric ABC long return, rectangles 0 to 10
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 0 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 10, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 1 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_0_10 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(530567829964630807812771906123/225179981368524800000000000000),(1390493807871657430672481196021/900719925474099200000000000000),(1402670679670076402596666153601/450359962737049600000000000000)]
    let inA : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
    let inB : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
    let ix : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
    let dst : R3 := ![(25194501894183/8796093022208),(1340860238515609/2251799813685248),(3733911382764621/1125899906842624)]
    let b0 : R3 := ![(5888338608497091/2417851639229258349412352),(6391527143146229/1208925819614629174706176),(-3266214742000465/604462909807314587353088)]
    let b1 : R3 := ![(-4302203985890909/2417851639229258349412352),(-3447453283779809/2417851639229258349412352),(-7233308778448901/19342813113834066795298816)]
    let mx : R3 := ![(-15392530669729252244446602609786940799069865959760068608/815304167362724785575357332784581986624094035289),(48225557214582289104436475585034492266429269826152169472/815304167362724785575357332784581986624094035289),(-110636558560096809833549643491298245878720389756598878208/815304167362724785575357332784581986624094035289)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
