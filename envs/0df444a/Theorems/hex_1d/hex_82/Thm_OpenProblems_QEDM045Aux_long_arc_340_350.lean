-- Prove2me | Theorems.hex_1d.hex_82.Thm_OpenProblems_QEDM045Aux_long_arc_340_350
-- name    : OpenProblems.QEDM045Aux.long_arc_340_350
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:02:29.430483+00:00
-- url     : https://prove2.me/theorems/1d82d7fe-4f27-5207-9d8b-942e92db57bf
-- title:
--   Symmetric ABC long return, rectangles 340 to 350
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 340 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 350, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 35 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_340_350 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5186399489800009/140737488355328),(-4726685561484599/140737488355328),(1152736734393289/35184372088832)]
    let inA : R3 := ![(5989494053897307/1208925819614629174706176),(2144320619283221/2417851639229258349412352),(5779452406917197/604462909807314587353088)]
    let inB : R3 := ![(5132869884529891/4835703278458516698824704),(3195786085276625/2417851639229258349412352),(-7655653727550643/4835703278458516698824704)]
    let ix : R3 := ![(643401967577943201521222675148707222597403851269724962816/9900118269732731755614523888743009044262301489455),(58355330571401063764826542086935876328217376641135935488/1980023653946546351122904777748601808852460297891),(674979603485720824123413874255630175476057729496244027392/9900118269732731755614523888743009044262301489455)]
    let dst : R3 := ![(5214461596642255/140737488355328),(-4959040490952629/140737488355328),(37390005149257/1099511627776)]
    let b0 : R3 := ![(599687251639943/604462909807314587353088),(5140355289407371/2417851639229258349412352),(1419731530522155/604462909807314587353088)]
    let b1 : R3 := ![(4615693185733191/1208925819614629174706176),(6434900620728347/2417851639229258349412352),(8221537556995751/2417851639229258349412352)]
    let mx : R3 := ![(-224236100178594547116254330635854194554254458704678092800/415432477281390962733980838978678325670618865517),(161756800076473552270452640430970197669101997731677732864/415432477281390962733980838978678325670618865517),(125173805851514049536127000107528614786937476930225569792/415432477281390962733980838978678325670618865517)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
