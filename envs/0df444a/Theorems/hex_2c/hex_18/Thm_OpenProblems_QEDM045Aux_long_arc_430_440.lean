-- Prove2me | Theorems.hex_2c.hex_18.Thm_OpenProblems_QEDM045Aux_long_arc_430_440
-- name    : OpenProblems.QEDM045Aux.long_arc_430_440
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:00:29.697666+00:00
-- url     : https://prove2.me/theorems/2c18f992-391f-5e44-8ac4-4dd538b7caf2
-- title:
--   Symmetric ABC long return, rectangles 430 to 440
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 430 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 440, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 44 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_430_440 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6133049146012669/140737488355328),(-6192724274101933/140737488355328),(1539755374862993/35184372088832)]
    let inA : R3 := ![(-5386661992357511/38685626227668133590597632),(-3344699547980087/4835703278458516698824704),(5501138608896067/9671406556917033397649408)]
    let inB : R3 := ![(-5950188169267927/604462909807314587353088),(6382798121417023/604462909807314587353088),(8301263322953501/4835703278458516698824704)]
    let ix : R3 := ![(-21593416562853383865094337348729562296405115911519409799168/41138774289245892586839720201386003001290079535181),(-25906993254235318616508535738208105932204075583255730978816/41138774289245892586839720201386003001290079535181),(35536004267083451209118503179231132004085698768728548704256/41138774289245892586839720201386003001290079535181)]
    let dst : R3 := ![(3242770652542491/70368744177664),(-2963531710099111/70368744177664),(204336895739261/4398046511104)]
    let b0 : R3 := ![(4800178906850529/4835703278458516698824704),(-1847358640524503/38685626227668133590597632),(-6790936089137283/9671406556917033397649408)]
    let b1 : R3 := ![(-6871784804005861/604462909807314587353088),(-433451971311031/18889465931478580854784),(7221001986787067/604462909807314587353088)]
    let mx : R3 := ![(846504180419879325735780414405315047195340169484322209792/1218869404828008311061655927391569998946268180905),(-3380662001576295235815227485664116508092115135403564990464/6094347024140041555308279636957849994731340904525),(-2465914661195698832641543746029224249079828500025268240384/6094347024140041555308279636957849994731340904525)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
