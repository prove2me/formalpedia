-- Prove2me | Theorems.hex_0b.hex_5e.Thm_OpenProblems_QEDM045Aux_short_arc_48_56
-- name    : OpenProblems.QEDM045Aux.short_arc_48_56
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:57:57.292484+00:00
-- url     : https://prove2.me/theorems/0b5ed614-1eae-5dad-994c-bd27b7d432c0
-- title:
--   Symmetric ABC short return, rectangles 48 to 56
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 48 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 56. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 7 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_48_56 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(7148399175023135/1125899906842624),(-6678602298353601/1125899906842624),(3708834709446189/562949953421312)]
    let inA : R3 := ![(3072352136966027/19342813113834066795298816),(-5126050230863375/9671406556917033397649408),(1238106164227799/4835703278458516698824704)]
    let inB : R3 := ![(-6899562088241561/604462909807314587353088),(8248760967271977/1208925819614629174706176),(6474580628903019/1208925819614629174706176)]
    let ix : R3 := ![(-28625168248758820201224736462791900462510037288177631232/125422037114514564486139295740323527210528701295),(-442098564331650620648753115111087365634909152792998313984/326097296497737867663962168924841170747374623367),(2023111362791589033110886664650489477144201752835000369152/1630486482488689338319810844624205853736873116835)]
    let dst : R3 := ![(2356695696525561/281474976710656),(-4976602244046781/1125899906842624),(4915679869664785/562949953421312)]
    let b0 : R3 := ![(1106436397171051/1208925819614629174706176),(-871702692911677/38685626227668133590597632),(-13030228594717/18889465931478580854784)]
    let b1 : R3 := ![(-196115859333277/18889465931478580854784),(-7061521359470503/302231454903657293676544),(1947607743513473/151115727451828646838272)]
    let mx : R3 := ![(6751411463008880069611923730142187084360279465454993408/9060803542956287514474652863309672418263396393),(-8684282460302652434260641825700752615586706331369734144/15101339238260479190791088105516120697105660655),(-20036896457411550164901545156708666855609252328868151296/45304017714781437572373264316548362091316981965)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/351843720888320000000) : ℝ) (696121915716556788781/351843720888320000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
