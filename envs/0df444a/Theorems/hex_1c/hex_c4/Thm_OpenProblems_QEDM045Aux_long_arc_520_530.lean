-- Prove2me | Theorems.hex_1c.hex_c4.Thm_OpenProblems_QEDM045Aux_long_arc_520_530
-- name    : OpenProblems.QEDM045Aux.long_arc_520_530
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:54:43.254701+00:00
-- url     : https://prove2.me/theorems/1cc4e484-6a53-5219-a99b-d958f8d70ff8
-- title:
--   Symmetric ABC long return, rectangles 520 to 530
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 520 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 530, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 53 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_520_530 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(1418326207803475/35184372088832),(-6946485051147861/140737488355328),(7558202294605991/140737488355328)]
    let inA : R3 := ![(6871784804005861/604462909807314587353088),(7221001986787067/604462909807314587353088),(-433451971311031/18889465931478580854784)]
    let inB : R3 := ![(-4800178906850529/4835703278458516698824704),(-6790936089137283/9671406556917033397649408),(-1847358640524503/38685626227668133590597632)]
    let ix : R3 := ![(-975338941692631582925800356817905766885511298876964864/507862252011670108910410826967622493479218691773),(2817131386191494264397694634028493763184182073397084160/507862252011670108910410826967622493479218691773),(-7049601273358398829771134771859063340483287443107217408/169287417337223369636803608989207497826406230591)]
    let dst : R3 := ![(6025796990286213/140737488355328),(-7326244215352241/140737488355328),(911567680087785/17592186044416)]
    let b0 : R3 := ![(5950188169267927/604462909807314587353088),(8301263322953501/4835703278458516698824704),(6382798121417023/604462909807314587353088)]
    let b1 : R3 := ![(5386661992357511/38685626227668133590597632),(5501138608896067/9671406556917033397649408),(-3344699547980087/4835703278458516698824704)]
    let mx : R3 := ![(1211241767751234545810045353436648446222167592355833577472/20569387144622945555539678837157500023927852565709),(583766276328622621552817974485452824066586953035171233792/20569387144622945555539678837157500023927852565709),(31474307530024031111398812791648767061906524984947245056/894321180200997632849551253789456522779471850683)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
