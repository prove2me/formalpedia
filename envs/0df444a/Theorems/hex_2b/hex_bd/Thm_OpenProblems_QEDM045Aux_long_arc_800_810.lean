-- Prove2me | Theorems.hex_2b.hex_bd.Thm_OpenProblems_QEDM045Aux_long_arc_800_810
-- name    : OpenProblems.QEDM045Aux.long_arc_800_810
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:02:37.585363+00:00
-- url     : https://prove2.me/theorems/2bbdb3a4-37cd-52a8-a2b4-f746532515df
-- title:
--   Symmetric ABC long return, rectangles 800 to 810
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 800 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 810, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 81 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_800_810 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(4808270249908823/70368744177664),(-1406380888019633/17592186044416),(5538515015696951/70368744177664)]
    let inA : R3 := ![(-4277230013162991/2417851639229258349412352),(1575369659898627/302231454903657293676544),(2940573053721357/604462909807314587353088)]
    let inB : R3 := ![(70342493527939/151115727451828646838272),(1548121358562225/1208925819614629174706176),(3317440594081291/2417851639229258349412352)]
    let ix : R3 := ![(-32608938403603037272248409263656015544541269461427027968/117578222301402618283074527534477166184117452679),(27111778000376980831772215684952161976267052006099648512/352734666904207854849223582603431498552352358037),(2628278028340032073892997595753067896079930319911780352/117578222301402618283074527534477166184117452679)]
    let dst : R3 := ![(4802005630830545/70368744177664),(-5764601411569727/70368744177664),(1422707024494115/17592186044416)]
    let b0 : R3 := ![(-8531538272945327/2417851639229258349412352),(-2454807959914079/1208925819614629174706176),(8541907154495019/4835703278458516698824704)]
    let b1 : R3 := ![(-2102499222946521/1208925819614629174706176),(4251766678774179/604462909807314587353088),(728170835649219/302231454903657293676544)]
    let mx : R3 := ![(-110801717386037954974348610680476467012953459490742599680/590843728200717200899248247681569521395419836339),(-47464144255303184875748765851672175849436294767697723392/590843728200717200899248247681569521395419836339),(58589413672762529481134462430702845039176189080351277056/590843728200717200899248247681569521395419836339)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
