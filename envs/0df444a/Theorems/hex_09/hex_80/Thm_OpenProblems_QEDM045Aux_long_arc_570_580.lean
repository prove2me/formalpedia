-- Prove2me | Theorems.hex_09.hex_80.Thm_OpenProblems_QEDM045Aux_long_arc_570_580
-- name    : OpenProblems.QEDM045Aux.long_arc_570_580
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:00:32.933959+00:00
-- url     : https://prove2.me/theorems/09801e63-1c9c-5d3e-8088-daa6e69352d4
-- title:
--   Symmetric ABC long return, rectangles 570 to 580
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 570 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 580, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 58 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_570_580 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6502533371149269/140737488355328),(-961483940069843/17592186044416),(1040856653768605/17592186044416)]
    let inA : R3 := ![(5189651106173643/2417851639229258349412352),(7307594065657829/19342813113834066795298816),(-2578056856718967/2417851639229258349412352)]
    let inB : R3 := ![(-3665413472602405/302231454903657293676544),(-5667605919536297/302231454903657293676544),(6400812539282033/2417851639229258349412352)]
    let ix : R3 := ![(1904563203995904899166129217114162343772590526961257807872/4941373119802510753207750404526060319869587605031),(-3302919956739816828700365592321574264893925737524199686144/11529870612872525090818084277227474079695704411739),(-9113673815033033411855450308583726915055368460882342313984/34589611838617575272454252831682422239087113235217)]
    let dst : R3 := ![(6529894585632465/140737488355328),(-7778476119178489/140737488355328),(8428693856799751/140737488355328)]
    let b0 : R3 := ![(8917399156837985/604462909807314587353088),(-5963554666074483/1208925819614629174706176),(-1035848864106089/75557863725914323419136)]
    let b1 : R3 := ![(-4325107814851433/2417851639229258349412352),(-2219303760628601/2417851639229258349412352),(-748569703121019/1208925819614629174706176)]
    let mx : R3 := ![(5246619611457729514556507840226879687063009250091466752/218627672191003604555518959913414725876205203249),(-1966144769527380757011517079980240271630361045330034688/99376214632274365707054072687915784489184183295),(-43725240182665951287896551018333521793130725103185690624/1093138360955018022777594799567073629381026016245)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
