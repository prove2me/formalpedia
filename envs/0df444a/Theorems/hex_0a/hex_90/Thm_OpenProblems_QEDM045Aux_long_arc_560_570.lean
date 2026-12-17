-- Prove2me | Theorems.hex_0a.hex_90.Thm_OpenProblems_QEDM045Aux_long_arc_560_570
-- name    : OpenProblems.QEDM045Aux.long_arc_560_570
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:58:36.612077+00:00
-- url     : https://prove2.me/theorems/0a909db0-ba08-5153-acd3-9092731b42ce
-- title:
--   Symmetric ABC long return, rectangles 560 to 570
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 560 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 570, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 57 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_560_570 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(3099071667692283/70368744177664),(-989136067344117/17592186044416),(7996940546780057/140737488355328)]
    let inA : R3 := ![(6442725148145811/9671406556917033397649408),(-5072322363128171/4835703278458516698824704),(3818162393107707/19342813113834066795298816)]
    let inB : R3 := ![(-149219566760709/18889465931478580854784),(5954785941305715/1208925819614629174706176),(8439923955520761/2417851639229258349412352)]
    let ix : R3 := ![(-66142727178713707096956341851181645087463086873831800832/367389527297792114088288876911270943417910396783),(-332208467147494482186648359506905408157865175562374348800/367389527297792114088288876911270943417910396783),(319093824739289891272468857379339891817377084286043160576/367389527297792114088288876911270943417910396783)]
    let dst : R3 := ![(6502533371149269/140737488355328),(-961483940069843/17592186044416),(1040856653768605/17592186044416)]
    let b0 : R3 := ![(5189651106173643/2417851639229258349412352),(7307594065657829/19342813113834066795298816),(-2578056856718967/2417851639229258349412352)]
    let b1 : R3 := ![(-3665413472602405/302231454903657293676544),(-5667605919536297/302231454903657293676544),(6400812539282033/2417851639229258349412352)]
    let mx : R3 := ![(1904563203995904899166129217114162343772590526961257807872/4941373119802510753207750404526060319869587605031),(-3302919956739816828700365592321574264893925737524199686144/11529870612872525090818084277227474079695704411739),(-9113673815033033411855450308583726915055368460882342313984/34589611838617575272454252831682422239087113235217)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
