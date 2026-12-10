-- Prove2me | solution 1 for SymQStab.Nine.monotoneStrict
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T04:28:24.856573+00:00
-- url     : https://prove2.me/submissions/c20b3482-9734-433c-9986-3a3e54c4387b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_7f.hex_00.Thm_SymQStab_Nine_slab00
import Theorems.hex_d8.hex_a6.Thm_SymQStab_Nine_slab01
import Theorems.hex_32.hex_2c.Thm_SymQStab_Nine_slab02
import Theorems.hex_e9.hex_21.Thm_SymQStab_Nine_slab03
import Theorems.hex_28.hex_98.Thm_SymQStab_Nine_slab04
import Theorems.hex_e4.hex_ed.Thm_SymQStab_Nine_slab05
import Theorems.hex_b0.hex_aa.Thm_SymQStab_Nine_slab06
import Theorems.hex_3e.hex_1c.Thm_SymQStab_Nine_slab07
import Theorems.hex_ac.hex_88.Thm_SymQStab_Nine_slab08
import Theorems.hex_97.hex_a8.Thm_SymQStab_Nine_slab09
import Theorems.hex_e3.hex_b3.Thm_SymQStab_Nine_slab10
import Theorems.hex_c1.hex_89.Thm_SymQStab_Nine_slab11
import Theorems.hex_07.hex_71.Thm_SymQStab_Nine_slab12
import Theorems.hex_ed.hex_ee.Thm_SymQStab_Nine_slab13
import Theorems.hex_1a.hex_f4.Thm_SymQStab_Nine_slab14
import Theorems.hex_19.hex_d4.Thm_SymQStab_Nine_slab15
import Theorems.hex_53.hex_1d.Thm_SymQStab_Nine_slab16
import Theorems.hex_50.hex_b5.Thm_SymQStab_Nine_slab17
import Theorems.hex_53.hex_89.Thm_SymQStab_Nine_slab18
import Theorems.hex_c1.hex_b5.Thm_SymQStab_Nine_slab19
import Theorems.hex_05.hex_bd.Thm_SymQStab_Nine_slab20
import Theorems.hex_3d.hex_2d.Thm_SymQStab_Nine_slab21
import Theorems.hex_3f.hex_7b.Thm_SymQStab_Nine_slab22
import Theorems.hex_83.hex_17.Thm_SymQStab_Nine_slab23
import Theorems.hex_9b.hex_15.Thm_SymQStab_Nine_slab24
import Theorems.hex_06.hex_a1.Thm_SymQStab_Nine_slab25
import Theorems.hex_54.hex_65.Thm_SymQStab_Nine_slab26
import Theorems.hex_61.hex_73.Thm_SymQStab_Nine_slab27
import Theorems.hex_08.hex_b3.Thm_SymQStab_Nine_slab28
import Theorems.hex_5f.hex_3c.Thm_SymQStab_Nine_slab29
import Theorems.hex_90.hex_eb.Thm_SymQStab_Nine_slab30
import Theorems.hex_82.hex_d8.Thm_SymQStab_Nine_slab31
import Theorems.hex_61.hex_5e.Thm_SymQStab_Nine_slab32
import Theorems.hex_d0.hex_23.Thm_SymQStab_Nine_slab33
import Theorems.hex_42.hex_35.Thm_SymQStab_Nine_slab34
import Theorems.hex_d9.hex_7c.Thm_SymQStab_Nine_slab35
import Theorems.hex_4e.hex_f9.Thm_SymQStab_Nine_slab36
import Theorems.hex_f7.hex_98.Thm_SymQStab_Nine_slabTransitivity
import Theorems.hex_49.hex_05.Thm_SymQStab_Nine_exteriorStrict

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

/--
The reduction target of the whole $q = 9$ proof (Section 4.7): the strict $q = 9$
inequality for balanced monotone Boolean non-dictators on $0 < \rho < 1$. The interior
interval $[3/20, 15/16]$ is settled by the $37$-slab assembly of Section 4.11; the
complementary bands $0 < \rho < 3/20$ and $15/16 < \rho < 1$ are settled by the exterior
claims of Section 4.8.
-/

theorem solution : MonotoneQ9Strict  := by
  intro N g ρ hbal hbool hmono hdict h0 h1
  have hfold : MonotoneSlabStrict (3 / 20) (15 / 16) := by
    intro N' g' ρ' hbal' hbool' hmono' hdict' hlo' hhi'
    have h1 := SymQStab.Nine.slabTransitivity (3 / 20) (1 / 4) (17 / 50) SymQStab.Nine.slab00 SymQStab.Nine.slab01
    have h2 := SymQStab.Nine.slabTransitivity (3 / 20) (17 / 50) (2 / 5) h1 SymQStab.Nine.slab02
    have h3 := SymQStab.Nine.slabTransitivity (3 / 20) (2 / 5) (93 / 200) h2 SymQStab.Nine.slab03
    have h4 := SymQStab.Nine.slabTransitivity (3 / 20) (93 / 200) (99 / 200) h3 SymQStab.Nine.slab04
    have h5 := SymQStab.Nine.slabTransitivity (3 / 20) (99 / 200) (257 / 500) h4 SymQStab.Nine.slab05
    have h6 := SymQStab.Nine.slabTransitivity (3 / 20) (257 / 500) (53 / 100) h5 SymQStab.Nine.slab06
    have h7 := SymQStab.Nine.slabTransitivity (3 / 20) (53 / 100) (271 / 500) h6 SymQStab.Nine.slab07
    have h8 := SymQStab.Nine.slabTransitivity (3 / 20) (271 / 500) (137 / 250) h7 SymQStab.Nine.slab08
    have h9 := SymQStab.Nine.slabTransitivity (3 / 20) (137 / 250) (139 / 250) h8 SymQStab.Nine.slab09
    have h10 := SymQStab.Nine.slabTransitivity (3 / 20) (139 / 250) (141 / 250) h9 SymQStab.Nine.slab10
    have h11 := SymQStab.Nine.slabTransitivity (3 / 20) (141 / 250) (143 / 250) h10 SymQStab.Nine.slab11
    have h12 := SymQStab.Nine.slabTransitivity (3 / 20) (143 / 250) (29 / 50) h11 SymQStab.Nine.slab12
    have h13 := SymQStab.Nine.slabTransitivity (3 / 20) (29 / 50) (147 / 250) h12 SymQStab.Nine.slab13
    have h14 := SymQStab.Nine.slabTransitivity (3 / 20) (147 / 250) (149 / 250) h13 SymQStab.Nine.slab14
    have h15 := SymQStab.Nine.slabTransitivity (3 / 20) (149 / 250) (151 / 250) h14 SymQStab.Nine.slab15
    have h16 := SymQStab.Nine.slabTransitivity (3 / 20) (151 / 250) (153 / 250) h15 SymQStab.Nine.slab16
    have h17 := SymQStab.Nine.slabTransitivity (3 / 20) (153 / 250) (31 / 50) h16 SymQStab.Nine.slab17
    have h18 := SymQStab.Nine.slabTransitivity (3 / 20) (31 / 50) (629 / 1000) h17 SymQStab.Nine.slab18
    have h19 := SymQStab.Nine.slabTransitivity (3 / 20) (629 / 1000) (637 / 1000) h18 SymQStab.Nine.slab19
    have h20 := SymQStab.Nine.slabTransitivity (3 / 20) (637 / 1000) (129 / 200) h19 SymQStab.Nine.slab20
    have h21 := SymQStab.Nine.slabTransitivity (3 / 20) (129 / 200) (653 / 1000) h20 SymQStab.Nine.slab21
    have h22 := SymQStab.Nine.slabTransitivity (3 / 20) (653 / 1000) (661 / 1000) h21 SymQStab.Nine.slab22
    have h23 := SymQStab.Nine.slabTransitivity (3 / 20) (661 / 1000) (669 / 1000) h22 SymQStab.Nine.slab23
    have h24 := SymQStab.Nine.slabTransitivity (3 / 20) (669 / 1000) (169 / 250) h23 SymQStab.Nine.slab24
    have h25 := SymQStab.Nine.slabTransitivity (3 / 20) (169 / 250) (687 / 1000) h24 SymQStab.Nine.slab25
    have h26 := SymQStab.Nine.slabTransitivity (3 / 20) (687 / 1000) (349 / 500) h25 SymQStab.Nine.slab26
    have h27 := SymQStab.Nine.slabTransitivity (3 / 20) (349 / 500) (71 / 100) h26 SymQStab.Nine.slab27
    have h28 := SymQStab.Nine.slabTransitivity (3 / 20) (71 / 100) (723 / 1000) h27 SymQStab.Nine.slab28
    have h29 := SymQStab.Nine.slabTransitivity (3 / 20) (723 / 1000) (369 / 500) h28 SymQStab.Nine.slab29
    have h30 := SymQStab.Nine.slabTransitivity (3 / 20) (369 / 500) (189 / 250) h29 SymQStab.Nine.slab30
    have h31 := SymQStab.Nine.slabTransitivity (3 / 20) (189 / 250) (389 / 500) h30 SymQStab.Nine.slab31
    have h32 := SymQStab.Nine.slabTransitivity (3 / 20) (389 / 500) (4 / 5) h31 SymQStab.Nine.slab32
    have h33 := SymQStab.Nine.slabTransitivity (3 / 20) (4 / 5) (41 / 50) h32 SymQStab.Nine.slab33
    have h34 := SymQStab.Nine.slabTransitivity (3 / 20) (41 / 50) (17 / 20) h33 SymQStab.Nine.slab34
    have h35 := SymQStab.Nine.slabTransitivity (3 / 20) (17 / 20) (9 / 10) h34 SymQStab.Nine.slab35
    have h36 := SymQStab.Nine.slabTransitivity (3 / 20) (9 / 10) (15 / 16) h35 SymQStab.Nine.slab36
    exact h36 N' g' ρ' hbal' hbool' hmono' hdict' hlo' hhi'
  have hI : InteriorStrict := by
    intro N' g' ρ' hbal' hbool' hmono' hdict' hlo' hhi'
    exact hfold N' g' ρ' hbal' hbool' hmono' hdict' hlo' hhi'
  have hE : ExteriorStrict := SymQStab.Nine.exteriorStrict
  by_cases hlo : ρ < 3 / 20
  · exact hE N g ρ hbal hbool hmono hdict h0 h1 (Or.inl hlo)
  · by_cases hhi : 15 / 16 < ρ
    · exact hE N g ρ hbal hbool hmono hdict h0 h1 (Or.inr hhi)
    · exact hI N g ρ hbal hbool hmono hdict (le_of_not_gt hlo) (le_of_not_gt hhi)
