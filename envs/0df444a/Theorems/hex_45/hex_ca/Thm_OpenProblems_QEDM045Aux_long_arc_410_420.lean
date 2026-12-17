-- Prove2me | Theorems.hex_45.hex_ca.Thm_OpenProblems_QEDM045Aux_long_arc_410_420
-- name    : OpenProblems.QEDM045Aux.long_arc_410_420
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:54:43.399312+00:00
-- url     : https://prove2.me/theorems/45ca5306-b150-5f32-9a59-c5f2c61c2d7a
-- title:
--   Symmetric ABC long return, rectangles 410 to 420
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 410 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 420, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 42 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_410_420 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6110480218766107/140737488355328),(-5699894078215347/140737488355328),(5528430930693515/140737488355328)]
    let inA : R3 := ![(3820691686852665/1208925819614629174706176),(2923880606975371/604462909807314587353088),(5835301011614229/1208925819614629174706176)]
    let inB : R3 := ![(8798443082905039/2417851639229258349412352),(8948015196139141/9671406556917033397649408),(5633818665321007/9671406556917033397649408)]
    let ix : R3 := ![(-888057471163613940939140675073939087713146893214515462144/18175280605153813292685397584461960509969002567113),(2048460989027466813188694343831462360204779951561770008576/18175280605153813292685397584461960509969002567113),(2294080297359758526659958524466693512411187074872025022464/18175280605153813292685397584461960509969002567113)]
    let dst : R3 := ![(6049402021518989/140737488355328),(-6130807816612851/140737488355328),(2979327365440845/70368744177664)]
    let b0 : R3 := ![(-3707608960221105/1208925819614629174706176),(495447271082359/302231454903657293676544),(98570410102331/75557863725914323419136)]
    let b1 : R3 := ![(-8120559700412503/2417851639229258349412352),(5647817921629361/1208925819614629174706176),(2536423130788537/604462909807314587353088)]
    let mx : R3 := ![(-82447176083929775368123177354761523353187610939103379456/161483532983486618611562402366470122510390712275),(-279851189486286188418814576613830559268483377850744832/1598846861222639788233291112539308143667234775),(-34521685426591166060569439466973730421711676046173011968/161483532983486618611562402366470122510390712275)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
