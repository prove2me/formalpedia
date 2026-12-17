-- Prove2me | Theorems.hex_22.hex_ef.Thm_OpenProblems_QEDM045Aux_long_arc_350_360
-- name    : OpenProblems.QEDM045Aux.long_arc_350_360
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:00:25.34891+00:00
-- url     : https://prove2.me/theorems/22ef41b6-0b3e-5b2a-97cc-ca0a6733e7d3
-- title:
--   Symmetric ABC long return, rectangles 350 to 360
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 350 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 360, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 36 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_350_360 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5214461596642255/140737488355328),(-4959040490952629/140737488355328),(37390005149257/1099511627776)]
    let inA : R3 := ![(599687251639943/604462909807314587353088),(5140355289407371/2417851639229258349412352),(1419731530522155/604462909807314587353088)]
    let inB : R3 := ![(4615693185733191/1208925819614629174706176),(6434900620728347/2417851639229258349412352),(8221537556995751/2417851639229258349412352)]
    let ix : R3 := ![(-224236100178594547116254330635854194554254458704678092800/415432477281390962733980838978678325670618865517),(161756800076473552270452640430970197669101997731677732864/415432477281390962733980838978678325670618865517),(125173805851514049536127000107528614786937476930225569792/415432477281390962733980838978678325670618865517)]
    let dst : R3 := ![(2585416867501153/70368744177664),(-5329027541257433/140737488355328),(5167779774872637/140737488355328)]
    let b0 : R3 := ![(-291784004963167/151115727451828646838272),(-7887132838347359/38685626227668133590597632),(5845627754968089/9671406556917033397649408)]
    let b1 : R3 := ![(-4275914327037161/1208925819614629174706176),(7754330992136623/604462909807314587353088),(359341726784321/37778931862957161709568)]
    let mx : R3 := ![(-6389687533699332853196143582007948359583088256546594881536/13368277095236921357972860804449450645929799516293),(-2420628895471664921635981992442630227698585680743220903936/13368277095236921357972860804449450645929799516293),(888687398452033371488586541120265928456810297468576071680/13368277095236921357972860804449450645929799516293)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
