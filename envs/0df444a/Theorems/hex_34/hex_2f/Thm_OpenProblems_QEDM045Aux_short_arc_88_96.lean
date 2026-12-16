-- Prove2me | Theorems.hex_34.hex_2f.Thm_OpenProblems_QEDM045Aux_short_arc_88_96
-- name    : OpenProblems.QEDM045Aux.short_arc_88_96
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:58:11.192289+00:00
-- url     : https://prove2.me/theorems/342f5a00-7d51-5240-82cc-138d08a30113
-- title:
--   Symmetric ABC short return, rectangles 88 to 96
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 88 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 96. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 12 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_88_96 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6735739981003973/562949953421312),(-2494432042212635/281474976710656),(4338652918937771/562949953421312)]
    let inA : R3 := ![(4722337772024253/1208925819614629174706176),(1477918251671431/151115727451828646838272),(459468278790119/37778931862957161709568)]
    let inB : R3 := ![(2366775444955939/1208925819614629174706176),(5883050630368603/9671406556917033397649408),(-3427749829511657/38685626227668133590597632)]
    let ix : R3 := ![(-111166681378851432002286737499546207697421083981255802880/12867700231543407532708539447769725614961198376261),(462878541802968278471063081783701785644619389326417985536/12867700231543407532708539447769725614961198376261),(721505773306085511840144011843109546948501953742903443456/12867700231543407532708539447769725614961198376261)]
    let dst : R3 := ![(3316048946263335/281474976710656),(-380990737876415/35184372088832),(1349946135255877/140737488355328)]
    let b0 : R3 := ![(-6979464808275491/4835703278458516698824704),(1285569888272373/302231454903657293676544),(4799340993003879/1208925819614629174706176)]
    let b1 : R3 := ![(5517751410787165/9671406556917033397649408),(7588424402852635/4835703278458516698824704),(4065328938268677/2417851639229258349412352)]
    let mx : R3 := ![(-1762944527458785525307039864211143526819564896028459008/5187274444243642144723869806112149990553863321),(638988933761451080820960483155403064490037860576002048/6783358888626301266177368207992811526108898189),(142146895758116293868550512539155206677307967521423360/5187274444243642144723869806112149990553863321)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/351843720888320000000) : ℝ) (696121915716556788781/351843720888320000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
