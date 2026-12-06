-- Prove2me | solution 1 for Hlawka290.bridge_adverse_triple_split_hard
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T21:58:24.298374+00:00
-- url     : https://prove2.me/submissions/1a4f58cc-dbc7-4c7e-abab-a3f5bd6e9508

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
import Definitions.hex_45.hex_f7.Def_Hlawka300BridgeTripleHardReplay01
import Definitions.hex_57.hex_8d.Def_Hlawka300BridgeTripleHardReplay02
import Definitions.hex_86.hex_2c.Def_Hlawka300BridgeTripleHardReplay03
import Definitions.hex_89.hex_26.Def_Hlawka300BridgeTripleHardReplay04
import Definitions.hex_2f.hex_60.Def_Hlawka300BridgeTripleHardReplay05
import Definitions.hex_2c.hex_5d.Def_Hlawka300BridgeTripleHardReplay06Part01
import Definitions.hex_08.hex_68.Def_Hlawka300BridgeTripleHardReplay06Part02
import Definitions.hex_da.hex_17.Def_Hlawka300BridgeTripleHardReplay06Part03Slice01
import Definitions.hex_96.hex_dc.Def_Hlawka300BridgeTripleHardReplay06Part03Slice02Check01
import Definitions.hex_2c.hex_9f.Def_Hlawka300BridgeTripleHardReplay06Part03Slice02Check02Join
import Definitions.hex_a0.hex_53.Def_Hlawka300BridgeTripleHardReplay06Part03Slice02Check03
import Definitions.hex_36.hex_74.Def_Hlawka300BridgeTripleHardReplay06Part03Slice02Check04
import Definitions.hex_ae.hex_ee.Def_Hlawka300BridgeTripleHardReplay06Part03Slice03Step01
import Definitions.hex_19.hex_32.Def_Hlawka300BridgeTripleHardReplay06Part03Slice03Step02TreeAssembly
import Definitions.hex_51.hex_bf.Def_Hlawka300BridgeTripleHardReplay06Part03Slice03Step03
import Definitions.hex_9b.hex_bb.Def_Hlawka300BridgeTripleHardReplay06Part03Slice03Step04
import Definitions.hex_e5.hex_47.Def_Hlawka300BridgeTripleHardReplay06Part03Slice04
import Definitions.hex_e7.hex_cb.Def_Hlawka300BridgeTripleHardReplay06Part03Slice05
import Definitions.hex_a0.hex_cd.Def_Hlawka300BridgeTripleHardReplay06Part03Slice06
import Definitions.hex_06.hex_4f.Def_Hlawka300BridgeTripleHardReplay06Part03Slice07
import Definitions.hex_fa.hex_3e.Def_Hlawka300BridgeTripleHardReplay06Part03Slice08
import Definitions.hex_5d.hex_cb.Def_Hlawka300BridgeTripleHardReplay06Part04
import Definitions.hex_a9.hex_8d.Def_Hlawka300BridgeTripleHardReplay07Part01
import Definitions.hex_1c.hex_30.Def_Hlawka300BridgeTripleHardReplay07Part02
import Definitions.hex_0a.hex_a6.Def_Hlawka300BridgeTripleHardReplay07Part03
import Definitions.hex_e3.hex_b0.Def_Hlawka300BridgeTripleHardReplay07Part04
import Definitions.hex_fd.hex_06.Def_Hlawka300BridgeTripleHardReplay08Part01
import Definitions.hex_51.hex_f7.Def_Hlawka300BridgeTripleHardReplay08Part02
import Definitions.hex_64.hex_bf.Def_Hlawka300BridgeTripleHardReplay08Part03
import Definitions.hex_3c.hex_41.Def_Hlawka300BridgeTripleHardReplay08Part04
import Definitions.hex_04.hex_dc.Def_Hlawka300BridgeTripleHardReplay09Part01Slice01
import Definitions.hex_ee.hex_4e.Def_Hlawka300BridgeTripleHardReplay09Part01Slice02
import Definitions.hex_1f.hex_fc.Def_Hlawka300BridgeTripleHardReplay09Part01Slice03
import Definitions.hex_f8.hex_49.Def_Hlawka300BridgeTripleHardReplay09Part01Slice04
import Definitions.hex_d3.hex_8c.Def_Hlawka300BridgeTripleHardReplay09Part01Slice05
import Definitions.hex_d6.hex_31.Def_Hlawka300BridgeTripleHardReplay09Part01Slice06
import Definitions.hex_2a.hex_d9.Def_Hlawka300BridgeTripleHardReplay09Part01Slice07
import Definitions.hex_3b.hex_5c.Def_Hlawka300BridgeTripleHardReplay09Part01Slice08
import Definitions.hex_74.hex_84.Def_Hlawka300BridgeTripleHardReplay09Part01Slice09
import Definitions.hex_ad.hex_e2.Def_Hlawka300BridgeTripleHardReplay09Part02
import Definitions.hex_8d.hex_f3.Def_Hlawka300BridgeTripleHardReplay09Part03
import Definitions.hex_4f.hex_ba.Def_Hlawka300BridgeTripleHardReplay10Part01
import Definitions.hex_a6.hex_fa.Def_Hlawka300BridgeTripleHardReplay10Part02
import Definitions.hex_f3.hex_1b.Def_Hlawka300BridgeTripleHardReplay10Part03
import Definitions.hex_c7.hex_cd.Def_Hlawka300BridgeTripleHardReplay10Part04
import Definitions.hex_54.hex_2d.Def_Hlawka300BridgeTripleHardReplay10Part05
import Definitions.hex_80.hex_d1.Def_Hlawka300BridgeTripleHardReplay11Part01
import Definitions.hex_4b.hex_aa.Def_Hlawka300BridgeTripleHardReplay11Part02
import Definitions.hex_c1.hex_13.Def_Hlawka300BridgeTripleHardReplay11Part03
import Definitions.hex_89.hex_39.Def_Hlawka300BridgeTripleHardReplay12Slice01
import Definitions.hex_f7.hex_4c.Def_Hlawka300BridgeTripleHardReplay12Slice02
import Definitions.hex_1a.hex_31.Def_Hlawka300BridgeTripleHardReplay12Slice03
import Definitions.hex_46.hex_6c.Def_Hlawka300BridgeTripleHardReplay12Slice04
import Definitions.hex_cd.hex_3d.Def_Hlawka300BridgeTripleHardReplay12Slice05
import Definitions.hex_19.hex_08.Def_Hlawka300BridgeTripleHardReplay12Slice06
import Definitions.hex_8e.hex_c9.Def_Hlawka300BridgeTripleHardReplay12Slice07
import Definitions.hex_9a.hex_0d.Def_Hlawka300BridgeTripleHardReplay12Slice08
import Definitions.hex_cb.hex_c8.Def_Hlawka300BridgeTripleHardReplay12Slice09
import Definitions.hex_78.hex_1b.Def_Hlawka300BridgeTripleHardReplay12Slice10
import Definitions.hex_76.hex_8d.Def_Hlawka300BridgeTripleHardReplay12Slice11
import Definitions.hex_12.hex_38.Def_Hlawka300BridgeTripleHardReplay12Slice12
import Definitions.hex_55.hex_bf.Def_Hlawka300BridgeTripleHardReplay12Slice13

set_option Elab.async false

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal.BridgeTripleSplitCases2_3_42_43_62

set_option autoImplicit false
set_option Elab.async false

def indices : Fin 5 → Fin 409 := ![2,3,42,43,62]

private def orders : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,1,2]]]
private def signs : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,false,true],![true,false,true]]]

private theorem pattern (i : Fin 5) : representativePattern (indices i) = (orders i, signs i) := by
  fin_cases i <;> decide +kernel

private theorem fixed3d1To61d20 {p : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    {s : Fin 3 → Fin 3 → Bool} (hp : 1 < p) (ha : (3 : ℝ) ≤ p) (hb : p ≤ (61/20 : ℝ))
    (negative : tripleDeficit p (cyclicConstant p) X < 0)
    (chart : OrderedChart p (lower300K p) (3 * lower300Q p) (693361/1000000) X o s) :
    OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X o s := by
  have values := affine_scalar_bandLower300Small3d1To61d20 p ha hb
  simp only [affineFrameK, affineScalarQ, zero_mul, sub_zero, add_zero] at values
  obtain ⟨hk, kBound, hq₀, hq₁, envelope, main⟩ := values
  have fixed := orderedChart_for_certified_frame (d := (693361/1000000 : ℝ)) hp
    (hk.trans kBound).le kBound.le hq₀ hq₁ envelope (by norm_num) main chart negative
  rw [show (3 : ℝ) * (841767/1000000 : ℝ) = (2525301/1000000 : ℝ) by norm_num] at fixed
  exact fixed

private theorem fixed61d20To31d10 {p : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    {s : Fin 3 → Fin 3 → Bool} (hp : 1 < p) (ha : (61/20 : ℝ) ≤ p) (hb : p ≤ (31/10 : ℝ))
    (negative : tripleDeficit p (cyclicConstant p) X < 0)
    (chart : OrderedChart p (lower300K p) (3 * lower300Q p) (693361/1000000) X o s) :
    OrderedChart p (55517/50000 : ℝ) (2464893/1000000 : ℝ) (10899/15625 : ℝ) X o s := by
  have values := affine_scalar_bandLower300Small61d20To31d10 p ha hb
  simp only [affineFrameK, affineScalarQ, zero_mul, sub_zero, add_zero] at values
  obtain ⟨hk, kBound, hq₀, hq₁, envelope, main⟩ := values
  have fixed := orderedChart_for_certified_frame (d := (10899/15625 : ℝ)) hp
    (hk.trans kBound).le kBound.le hq₀ hq₁ envelope (by norm_num) main chart negative
  rw [show (3 : ℝ) * (821631/1000000 : ℝ) = (2464893/1000000 : ℝ) by norm_num] at fixed
  exact fixed

theorem exclude (p : ℝ) (ha : (3 : ℝ) ≤ p) (hb : p ≤ 31/10) (i : Fin 5) (X : Matrix3)
    (negative : tripleDeficit p (cyclicConstant p) X < 0)
    (chart : OrderedChart p (lower300K p) (3 * lower300Q p) (693361/1000000) X
      (representativePattern (indices i)).1 (representativePattern (indices i)).2) : False := by
  have hp : 1 < p := by linarith only [ha]
  rw [pattern i] at chart
  fin_cases i
  · rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · apply exclude300Triple2CompactWindow3D1To61D20 p ha hi0 X
      change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,true]]
      simp only [Rat.cast_div, Rat.cast_ofNat]
      convert fixed3d1To61d20 hp ha hi0 negative chart using 1 <;> decide +kernel
    apply exclude300Triple2CompactWindow61D20To31D10Fast p lo0.le hb X
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,true]]
    simp only [Rat.cast_div, Rat.cast_ofNat]
    convert fixed61d20To31d10 hp lo0.le hb negative chart using 1 <;> decide +kernel
  · rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · apply exclude300Triple3CompactWindow3D1To61D20 p ha hi0 X
      change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,false]]
      simp only [Rat.cast_div, Rat.cast_ofNat]
      convert fixed3d1To61d20 hp ha hi0 negative chart using 1 <;> decide +kernel
    apply exclude300Triple3CompactWindow61D20To31D10Fast p lo0.le hb X
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,false]]
    simp only [Rat.cast_div, Rat.cast_ofNat]
    convert fixed61d20To31d10 hp lo0.le hb negative chart using 1 <;> decide +kernel
  · rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · apply exclude300Triple42CompactWindow3D1To61D20 p ha hi0 X
      change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,true,false]]
      simp only [Rat.cast_div, Rat.cast_ofNat]
      convert fixed3d1To61d20 hp ha hi0 negative chart using 1 <;> decide +kernel
    apply exclude300Triple42CompactWindow61D20To31D10Fast p lo0.le hb X
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,true,false]]
    simp only [Rat.cast_div, Rat.cast_ofNat]
    convert fixed61d20To31d10 hp lo0.le hb negative chart using 1 <;> decide +kernel
  · rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · apply exclude300Triple43CompactWindow3D1To61D20 p ha hi0 X
      change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,false,false]]
      simp only [Rat.cast_div, Rat.cast_ofNat]
      convert fixed3d1To61d20 hp ha hi0 negative chart using 1 <;> decide +kernel
    apply exclude300Triple43CompactWindow61D20To31D10Fast p lo0.le hb X
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,false,false]]
    simp only [Rat.cast_div, Rat.cast_ofNat]
    convert fixed61d20To31d10 hp lo0.le hb negative chart using 1 <;> decide +kernel
  · rcases le_or_gt p (61/20 : ℝ) with hi0 | lo0
    · apply exclude300Triple62CompactWindow3D1To61D20 p ha hi0 X
      change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,true],![true,false,true]]
      simp only [Rat.cast_div, Rat.cast_ofNat]
      convert fixed3d1To61d20 hp ha hi0 negative chart using 1 <;> decide +kernel
    apply exclude300Triple62CompactWindow61D20To31D10Fast p lo0.le hb X
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,true],![true,false,true]]
    simp only [Rat.cast_div, Rat.cast_ofNat]
    convert fixed61d20To31d10 hp lo0.le hb negative chart using 1 <;> decide +kernel

end HlawkaSchatten.MiddlePrimal.BridgeTripleSplitCases2_3_42_43_62
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (i : Fin 5) :
    Lower300Adverse p ((![2,3,42,43,62] : Fin 5 → Fin 409) i) := by
  intro κ P _ state chart
  exact BridgeTripleSplitCases2_3_42_43_62.exclude p ha hb i (pairOrbitRow P) state.negative chart

#print axioms solution
