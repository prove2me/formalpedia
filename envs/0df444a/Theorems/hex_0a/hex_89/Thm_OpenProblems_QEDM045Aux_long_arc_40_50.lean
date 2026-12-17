-- Prove2me | Theorems.hex_0a.hex_89.Thm_OpenProblems_QEDM045Aux_long_arc_40_50
-- name    : OpenProblems.QEDM045Aux.long_arc_40_50
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:05:32.320007+00:00
-- url     : https://prove2.me/theorems/0a8944f9-1db8-58a8-8be5-dd0339b5d10e
-- title:
--   Symmetric ABC long return, rectangles 40 to 50
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 40 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 50, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 5 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_40_50 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5982673824990395/1125899906842624),(-7239729007113441/1125899906842624),(2969653314681679/562949953421312)]
    let inA : R3 := ![(-5657149890428417/4835703278458516698824704),(-2048270743467831/38685626227668133590597632),(7030936813862213/19342813113834066795298816)]
    let inB : R3 := ![(-3951359096605625/604462909807314587353088),(6151270270496881/302231454903657293676544),(4946520237387497/302231454903657293676544)]
    let ix : R3 := ![(-1056526432085165051593669564306607337959689840745594748928/1286769772311224188782772418731933801061579280653),(-404298649644691268892529312317580513892391052088990236672/1286769772311224188782772418731933801061579280653),(80782566465444702877876448815962904665488746947759046656/1286769772311224188782772418731933801061579280653)]
    let dst : R3 := ![(7927832379967635/1125899906842624),(-6036197404216547/1125899906842624),(4121500828363981/562949953421312)]
    let b0 : R3 := ![(6966920934540157/38685626227668133590597632),(-4362297005279053/19342813113834066795298816),(2296656482651603/618970019642690137449562112)]
    let b1 : R3 := ![(-2818774701690473/151115727451828646838272),(5199418785061603/38685626227668133590597632),(5393835899354255/302231454903657293676544)]
    let mx : R3 := ![(938393160948811036599120668976218260693630668823978181656576/719195376845602715718739294170432658918847120267931),(-2423196886508114963399686532209234145093276641256910213873664/719195376845602715718739294170432658918847120267931),(333014035255323170118077535048223105048806319634756585652224/239731792281867571906246431390144219639615706755977)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
