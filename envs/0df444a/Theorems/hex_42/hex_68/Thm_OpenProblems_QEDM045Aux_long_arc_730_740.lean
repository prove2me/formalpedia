-- Prove2me | Theorems.hex_42.hex_68.Thm_OpenProblems_QEDM045Aux_long_arc_730_740
-- name    : OpenProblems.QEDM045Aux.long_arc_730_740
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:54:42.563781+00:00
-- url     : https://prove2.me/theorems/426807df-24c8-5714-a557-9a90eec7b16a
-- title:
--   Symmetric ABC long return, rectangles 730 to 740
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 730 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 740, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 74 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_730_740 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(4382499300904729/70368744177664),(-2530968603789603/35184372088832),(4977903696355597/70368744177664)]
    let inA : R3 := ![(8052426423797925/1208925819614629174706176),(713849673453139/75557863725914323419136),(2907815108660713/302231454903657293676544)]
    let inB : R3 := ![(4710545442463903/2417851639229258349412352),(3291800781165315/4835703278458516698824704),(42005165974065/75557863725914323419136)]
    let ix : R3 := ![(-9145634440805956527483865950883476284962757467522990080/215918687140700380807201948276441695582935242787),(13511685069329680141724881053193829874501229847171301376/215918687140700380807201948276441695582935242787),(15505562245463003417107924017783544049685696184733138944/215918687140700380807201948276441695582935242787)]
    let dst : R3 := ![(543763595408989/8796093022208),(-5277553784306017/70368744177664),(324521643055931/4398046511104)]
    let b0 : R3 := ![(-7627928289185403/1208925819614629174706176),(7983793420176871/2417851639229258349412352),(1606392551551705/604462909807314587353088)]
    let b1 : R3 := ![(-294588295697071/151115727451828646838272),(5945112207067145/2417851639229258349412352),(2674743260321069/1208925819614629174706176)]
    let mx : R3 := ![(-86867736539730116826440087892113499663131461460003127296/333103124479502701215606857181477886704403184623),(-33273193857769295148976414840938059494299982489075056640/333103124479502701215606857181477886704403184623),(-39560923005275848175854610716001707559721633123624026112/333103124479502701215606857181477886704403184623)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
