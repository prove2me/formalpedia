-- Prove2me | Theorems.hex_0e.hex_42.Thm_OpenProblems_QEDM045Aux_short_arc_32_40
-- name    : OpenProblems.QEDM045Aux.short_arc_32_40
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:58:06.119485+00:00
-- url     : https://prove2.me/theorems/0e4291d3-da62-555a-a6fe-637665f1ecf2
-- title:
--   Symmetric ABC short return, rectangles 32 to 40
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 32 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 40. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 5 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_32_40 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(3094979016512435/562949953421312),(-2558732930008487/562949953421312),(1862665665009355/562949953421312)]
    let inA : R3 := ![(-5517751410787165/9671406556917033397649408),(4065328938268677/2417851639229258349412352),(7588424402852635/4835703278458516698824704)]
    let inB : R3 := ![(6979464808275491/4835703278458516698824704),(4799340993003879/1208925819614629174706176),(1285569888272373/302231454903657293676544)]
    let ix : R3 := ![(-606551306368572596060362556870942419416073818095757557760/705469324417135221971664706219154084717978587033),(168118947803309688267460480505518413345299682690961768448/705469324417135221971664706219154084717978587033),(48906465277455555627511751236972859706749176838140985344/705469324417135221971664706219154084717978587033)]
    let dst : R3 := ![(747834232008783/140737488355328),(-226241534505889/35184372088832),(2969653386606725/562949953421312)]
    let b0 : R3 := ![(-2366775444955939/1208925819614629174706176),(-3427749829511657/38685626227668133590597632),(5883050630368603/9671406556917033397649408)]
    let b1 : R3 := ![(-4722337772024253/1208925819614629174706176),(459468278790119/37778931862957161709568),(1477918251671431/151115727451828646838272)]
    let mx : R3 := ![(-6313366779178204137410800228038884341791058536593985896448/12867700231543406267178760400816093986040402572715),(-2415922506577783601603968422935727653161667477078454304768/12867700231543406267178760400816093986040402572715),(96544950452981249432958511967595992068656698341646663680/2573540046308681253435752080163218797208080514543)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/351843720888320000000) : ℝ) (696121915716556788781/351843720888320000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
