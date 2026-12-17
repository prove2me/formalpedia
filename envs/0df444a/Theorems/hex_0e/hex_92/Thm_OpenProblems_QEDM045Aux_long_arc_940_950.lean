-- Prove2me | Theorems.hex_0e.hex_92.Thm_OpenProblems_QEDM045Aux_long_arc_940_950
-- name    : OpenProblems.QEDM045Aux.long_arc_940_950
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:05:21.614418+00:00
-- url     : https://prove2.me/theorems/0e9239ec-6be9-5dab-b976-527cf5c2cb38
-- title:
--   Symmetric ABC long return, rectangles 940 to 950
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 940 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 950, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 95 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_940_950 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5697685185293219/70368744177664),(-6647316957493065/70368744177664),(6591105520111419/70368744177664)]
    let inA : R3 := ![(-4355182222642241/2417851639229258349412352),(-1502866804920801/604462909807314587353088),(679705561549359/302231454903657293676544)]
    let inB : R3 := ![(-7169329169711489/2417851639229258349412352),(3316912185022987/604462909807314587353088),(2403200469156507/4835703278458516698824704)]
    let ix : R3 := ![(-283957180264148061179236418819675206671489667593106620416/1593952777433747292940564252502941486098955426619),(-179099036824053672965728732004395229515702497134837235712/1593952777433747292940564252502941486098955426619),(849968080206926486305896488384133115345607293900597231616/4781858332301241878821692757508824458296866279857)]
    let dst : R3 := ![(5877867052995977/70368744177664),(-3254631697989659/35184372088832),(6784534739855719/70368744177664)]
    let b0 : R3 := ![(4302203985890909/2417851639229258349412352),(-7233308778448901/19342813113834066795298816),(-3447453283779809/2417851639229258349412352)]
    let b1 : R3 := ![(-5888338608497091/2417851639229258349412352),(-3266214742000465/604462909807314587353088),(6391527143146229/1208925819614629174706176)]
    let mx : R3 := ![(100041520556723440190906623637254833171774273326675918848/271768055787574926373504487442634431693713093099),(-261244810484780575778419802067594637481859917516027985920/815304167362724779120513462327903295081139279297),(-128755735867462162498462321900542256019624545330147622912/815304167362724779120513462327903295081139279297)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
