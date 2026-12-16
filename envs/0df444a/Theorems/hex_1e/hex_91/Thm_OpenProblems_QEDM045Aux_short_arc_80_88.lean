-- Prove2me | Theorems.hex_1e.hex_91.Thm_OpenProblems_QEDM045Aux_short_arc_80_88
-- name    : OpenProblems.QEDM045Aux.short_arc_80_88
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:58:08.6098+00:00
-- url     : https://prove2.me/theorems/1e91e6d9-db96-55f2-b3dd-bb19a263fcee
-- title:
--   Symmetric ABC short return, rectangles 80 to 88
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 80 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 88. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 11 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_80_88 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(3076438660763769/281474976710656),(-2124841380792903/281474976710656),(4619216321855195/562949953421312)]
    let inA : R3 := ![(6899562088241561/604462909807314587353088),(6474580628903019/1208925819614629174706176),(8248760967271977/1208925819614629174706176)]
    let inB : R3 := ![(-3072352136966027/19342813113834066795298816),(1238106164227799/4835703278458516698824704),(-5126050230863375/9671406556917033397649408)]
    let ix : R3 := ![(48950143900611525226784802047105426447782101622328393728/815243241244344746221463712110434122825421795795),(41217414994451275364563615532378702058256206292515291136/815243241244344746221463712110434122825421795795),(1048254712201152620373783193536455776065202680917655552/163048648248868949244292742422086824565084359159)]
    let dst : R3 := ![(6735739981003973/562949953421312),(-2494432042212635/281474976710656),(4338652918937771/562949953421312)]
    let b0 : R3 := ![(4722337772024253/1208925819614629174706176),(1477918251671431/151115727451828646838272),(459468278790119/37778931862957161709568)]
    let b1 : R3 := ![(2366775444955939/1208925819614629174706176),(5883050630368603/9671406556917033397649408),(-3427749829511657/38685626227668133590597632)]
    let mx : R3 := ![(-111166681378851432002286737499546207697421083981255802880/12867700231543407532708539447769725614961198376261),(462878541802968278471063081783701785644619389326417985536/12867700231543407532708539447769725614961198376261),(721505773306085511840144011843109546948501953742903443456/12867700231543407532708539447769725614961198376261)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/351843720888320000000) : ℝ) (696121915716556788781/351843720888320000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
