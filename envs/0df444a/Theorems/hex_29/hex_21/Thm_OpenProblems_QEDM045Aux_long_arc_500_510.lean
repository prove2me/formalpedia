-- Prove2me | Theorems.hex_29.hex_21.Thm_OpenProblems_QEDM045Aux_long_arc_500_510
-- name    : OpenProblems.QEDM045Aux.long_arc_500_510
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:56:20.884078+00:00
-- url     : https://prove2.me/theorems/292174ee-82c6-56c6-ad58-3f11326eeeef
-- title:
--   Symmetric ABC long return, rectangles 500 to 510
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 500 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 510, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 51 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_500_510 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5770133753063625/140737488355328),(-6648963106647897/140737488355328),(7533913827194239/140737488355328)]
    let inA : R3 := ![(7534992179676093/9671406556917033397649408),(-6084596952580815/9671406556917033397649408),(-1635236100650235/9671406556917033397649408)]
    let inB : R3 := ![(-2003500468463987/302231454903657293676544),(3258149737034003/302231454903657293676544),(-1738915958041501/302231454903657293676544)]
    let ix : R3 := ![(230671709904971391294544212251190130603914656405883191296/233859265265022111848041649971918048005565251531),(-9733039743101855532102118249860742659074348739272376320/233859265265022111848041649971918048005565251531),(-94668669380233377562224971703604224689782475756304072704/77953088421674037282680549990639349335188417177)]
    let dst : R3 := ![(5644766133167231/140737488355328),(-853306927268667/17592186044416),(3747331147212089/70368744177664)]
    let b0 : R3 := ![(4095557061503355/1208925819614629174706176),(-7092031181877905/4835703278458516698824704),(-888114368498305/604462909807314587353088)]
    let b1 : R3 := ![(-2453015252228873/302231454903657293676544),(-2175980861535335/604462909807314587353088),(-1818795988044781/302231454903657293676544)]
    let mx : R3 := ![(81318261506075353298733142481841742892655679165643620352/473485574051945956848233239271959810037814747175),(-188149836203987075803461005585643678725028655319757094912/1420456722155837870544699717815879430113444241525),(-216472649227814778915840410507779896138845477960299839488/1420456722155837870544699717815879430113444241525)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
