-- Prove2me | solution 1 for Hlawka330.b1r36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:33:27.616267+00:00
-- url     : https://prove2.me/submissions/f9acf1a0-429c-4f0e-b44e-a9a48b5902aa

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative539d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111289478647, 10111289478650), (10222943761163, 10222943761166), (10334961223364, 10334961223367),
  (10447340260662, 10447340260665), (10560079287679, 10560079287682), (10673176737878, 10673176737881), (10786631063195, 10786631063198),
  (10900440733690, 10900440733693), (11014604237201, 11014604237204), (11129120079006, 11129120079009), (11243986781504, 11243986781507),
  (11359202883891, 11359202883894), (11474766941849, 11474766941852), (11590677527253, 11590677527256), (11706933227866, 11706933227869),
  (11823532647057, 11823532647060), (11940474403524, 11940474403527), (12057757131016, 12057757131019), (12175379478069, 12175379478072),
  (12293340107747, 12293340107750), (12411637697386, 12411637697389), (12530270938352, 12530270938355), (12649238535792, 12649238535795),
  (12768539208406, 12768539208409), (12888171688212, 12888171688215), (13008134720322, 13008134720325), (13128427062723, 13128427062726),
  (13249047486065, 13249047486068), (13369994773446, 13369994773449), (13491267720213, 13491267720216), (13612865133758, 13612865133761),
  (13734785833324, 13734785833327), (13857028649815, 13857028649818), (13979592425605, 13979592425608), (14102476014360, 14102476014363),
  (14225678280857, 14225678280860), (14349198100808, 14349198100811), (14473034360691, 14473034360694), (14597185957582, 14597185957585),
  (14721651798991, 14721651798994), (14846430802701, 14846430802704), (14971521896611, 14971521896614), (15096924018584, 15096924018587),
  (15222636116298, 15222636116301), (15348657147092, 15348657147095), (15474986077830, 15474986077833), (15601621884754, 15601621884757),
  (15728563553349, 15728563553352), (15855810078204, 15855810078207), (15983360462885, 15983360462888), (16111213719799, 16111213719802),
  (16239368870067, 16239368870070), (16367824943406, 16367824943409), (16496580977995, 16496580977998), (16625636020367, 16625636020370),
  (16754989125281, 16754989125284), (16884639355614, 16884639355617), (17014585782244, 17014585782247), (17144827483939, 17144827483942),
  (17275363547249, 17275363547252), (17406193066401, 17406193066404), (17537315143189, 17537315143192), (17668728886878, 17668728886881),
  (17800433414098, 17800433414101), (17932427848745, 17932427848748), (18064711321887, 18064711321890), (18197282971667, 18197282971670),
  (18330141943210, 18330141943213), (18463287388529, 18463287388532), (18596718466436, 18596718466439), (18730434342454, 18730434342457),
  (18864434188732, 18864434188735), (18998717183952, 18998717183955), (19133282513255, 19133282513258), (19268129368150, 19268129368153),
  (19403256946440, 19403256946443), (19538664452137, 19538664452140), (19674351095386, 19674351095389), (19810316092388, 19810316092391),
  (19946558665325, 19946558665328), (20083078042287, 20083078042290), (20219873457195, 20219873457198), (20356944149732, 20356944149735),
  (20494289365274, 20494289365277), (20631908354817, 20631908354820), (20769800374914, 20769800374917), (20907964687601, 20907964687604),
  (21046400560338, 21046400560341), (21185107265941, 21185107265944), (21324084082517, 21324084082520), (21463330293404, 21463330293407),
  (21602845187110, 21602845187113), (21742628057249, 21742628057252), (21882678202483, 21882678202486), (22022994926464, 22022994926467),
  (22163577537775, 22163577537778), (22304425349876, 22304425349879), (22445537681044, 22445537681047), (22586913854320, 22586913854323),
  (22728553197456, 22728553197459), (22870455042860, 22870455042863), (23012618727545, 23012618727548), (23155043593073, 23155043593076),
  (23297728985512, 23297728985515), (23440674255380, 23440674255383), (23583878757595, 23583878757598), (23727341851432, 23727341851435),
  (23871062900469, 23871062900472), (24015041272545, 24015041272548), (24159276339711, 24159276339714), (24303767478183, 24303767478186),
  (24448514068301, 24448514068304), (24593515494482, 24593515494485), (24738771145176, 24738771145179), (24884280412823, 24884280412826),
  (25030042693815, 25030042693818), (25176057388446, 25176057388449), (25322323900880, 25322323900883), (25468841639102, 25468841639105),
  (25615610014885, 25615610014888), (25762628443746, 25762628443749), (25909896344911, 25909896344914), (26057413141271, 26057413141274),
  (26205178259351, 26205178259354), (26353191129268, 26353191129271), (26501451184698, 26501451184701), (26649957862836, 26649957862839),
  (26798710604362, 26798710604365)
]

def supportGridRelative539d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative539d160n128[i.val]!⟩

theorem supportGridValidRelative539d160n128 : supportGridRelative539d160n128.Valid (539/379:ℚ) (539/379:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1077/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (571726418623/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1573088473257/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3071726418623/2500000000000 : ℝ) ^ (1077/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3071726418623/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(1077/320:ℚ)) ⟨3071726418623, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13859994147749/10000000000000 : ℝ) ^ (1077/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13859994147749/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1077/320:ℚ)) ⟨13859994147749, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1077/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(551557831/450993750:ℚ),(6541160469/3006625000:ℚ),(720403/1000000:ℚ),(571726418623/2500000000000:ℚ),(1573088473257/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0360_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001557/2500000000000:ℚ),(216981/100000000:ℚ),(216981/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0360_0_valid : cap_relativeHlawka330Band1Box0360_0.Valid (1077/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0360_0) (p:=(1077/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2282852077/2500000000000:ℚ)⟩,⟨(2282852077/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2282852077/2500000000000:ℚ),(2282852077/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0360_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001557/2500000000000:ℚ),(21057/50000000:ℚ),(216981/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0360_1_valid : cap_relativeHlawka330Band1Box0360_1.Valid (1077/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0360_1) (p:=(1077/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2282852077/2500000000000:ℚ)⟩,⟨(885897923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(885897923/10000000000000:ℚ),(2282852077/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0360_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499453539057/2500000000000:ℚ),(391849/100000000:ℚ),(27121/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0360_2_valid : cap_relativeHlawka330Band1Box0360_2.Valid (1077/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0360_2) (p:=(1077/320:ℚ)) (caps:=![⟨(885897923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(885897923/10000000000000:ℚ),(2282852077/2500000000000:ℚ)⟩,⟨(2282852077/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2282852077/2500000000000:ℚ),(2282852077/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0360_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977550823793/10000000000000:ℚ),(503229/25000000:ℚ),(108421/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0360_3_valid : cap_relativeHlawka330Band1Box0360_3.Valid (1077/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0360_3) (p:=(1077/320:ℚ)) (caps:=![⟨(2282852077/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2282852077/2500000000000:ℚ),(2282852077/2500000000000:ℚ)⟩,⟨(9412215057/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9412215057/1000000000000:ℚ),(2282852077/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0360_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977550823793/10000000000000:ℚ),(108421/50000000:ℚ),(503229/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0360_4_valid : cap_relativeHlawka330Band1Box0360_4.Valid (1077/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0360_4) (p:=(1077/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2282852077/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9412215057/1000000000000:ℚ)⟩,⟨(2282852077/2500000000000:ℚ),(2282852077/2500000000000:ℚ)⟩,⟨(2282852077/2500000000000:ℚ),(9412215057/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0360_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001557/2500000000000:ℚ),(1114949/100000000:ℚ),(216981/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0360_5_valid : cap_relativeHlawka330Band1Box0360_5.Valid (1077/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0360_5) (p:=(1077/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2282852077/2500000000000:ℚ)⟩,⟨(9412215057/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9412215057/1000000000000:ℚ),(2282852077/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0360_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247193852341/1250000000000:ℚ),(503229/25000000:ℚ),(1114237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0360_6_valid : cap_relativeHlawka330Band1Box0360_6.Valid (1077/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0360_6) (p:=(1077/320:ℚ)) (caps:=![⟨(2282852077/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2282852077/2500000000000:ℚ),(9412215057/1000000000000:ℚ)⟩,⟨(9412215057/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9412215057/1000000000000:ℚ),(9412215057/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0360_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1114949/100000000:ℚ),(1114949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0360_7_valid : cap_relativeHlawka330Band1Box0360_7.Valid (1077/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0360_7) (p:=(1077/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9412215057/1000000000000:ℚ)⟩,⟨(9412215057/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9412215057/1000000000000:ℚ),(9412215057/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0360_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247193852341/1250000000000:ℚ),(1114237/100000000:ℚ),(503229/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0360_8_valid : cap_relativeHlawka330Band1Box0360_8.Valid (1077/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0360_8) (p:=(1077/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2282852077/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9412215057/1000000000000:ℚ)⟩,⟨(9412215057/1000000000000:ℚ),(2282852077/2500000000000:ℚ)⟩,⟨(9412215057/1000000000000:ℚ),(9412215057/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0360 : ChartReplay 128 102 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative539d160n128 (by decide) (539/379:ℚ) 2427492955581819669410242959494855969941192651025755211664660591265775446847049778840096665936660723238703352277186273393018962702808379330331734944155307086053923502823471598425302206875951483772649027461994402391530743120512123201263838831756091194411799827192140075719901920231174462327076932070081345382866571356981626457388550338268268190955462497522124613085705654728530910387841011834220260073053228280463048235242777164773522443436218206808357088715289267879728672513967889447703131113496900626256603518458914000474612399615585503664845548080202073908914937942896350170581318506594061764923782302028344269184627086465785646023642860330251565339796067538651552450307718771341584522646568574806259885725166816023826647947065237924487191301021215117630397971563987366483503634360080797673364728062948164912797965619200829628135344619039454376909954552741353374857599865968716395548761354887009110369911960032625043601226995576376985611541395033108284145681396232091878254234966927232717464888059608880344185357361447427794705353588767165724762752297746691119812465382811307565240824872537142891750513684308721351994719904967854017573866475556366850832437702907630638626159341963702462071854978678569305317248680659702936677351566613434682256204974506632353759913272212209958998665691828761012783908644625023699445490824283617227947358912198498836225590593924506711097898569251060448597929640074330940318946754338874406718260670068577950416748496732367797432691310890562310665041013492922126549889126513816095556346099654832700113838963684409688979674048214414366383247418836174463464771724850380955712465182609978198133200805122102673061369601169353464315858229632360547629824791448879445911077319035253632634397344180103655119137176254830499283152883847090733800155393502873431008055235403769519958021404967673030805123777062322077030922660179932554508833078471540193368248964135370069067633921460286819671828102231951448385801199980765323935100166145029767950157600113226057812343083428334371464000268005740091938193482087412827879420613130292252517343080704878396396778802442239096233422883975513444740176339464143453634754947878656076831931770101915738809296125543440182599451408223128597003564239091745258552645633164295443180012194034560141218517881777805681563707376992509312483128592984581653293322461676384163664491195055619065303504768134934511269647882119225115491909145585148324409129780679521998765082371025245242900400210398302652649634185937212196970318181140360106827224340612168923918202126229750447898896822863485430706888212272137526465846647395463589101292917300167546557413504505308586457349154709388351174754179057 j.val
  caps := ![cap_relativeHlawka330Band1Box0360_0,cap_relativeHlawka330Band1Box0360_1,cap_relativeHlawka330Band1Box0360_2,cap_relativeHlawka330Band1Box0360_3,cap_relativeHlawka330Band1Box0360_4,cap_relativeHlawka330Band1Box0360_5,cap_relativeHlawka330Band1Box0360_6,cap_relativeHlawka330Band1Box0360_7,cap_relativeHlawka330Band1Box0360_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0360_0 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3765753311561132825078190524165037435472866184786042484406823726205029709937793275950500757807198094347499546207546422224194357470716600761506136498908661569787924047073468339577573343086486626064337599254403323850847389948298222141201352725737728 (-13040548378654086630063441/3006625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_1 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3765685823961931575327305887007156017863644741002379026984053627929614576160908605241321597523679434481960694893313200484925310539265923142655900552963771725522592673394408572397604559137170799233794918667693867565159887825262149784113757781078272 (-13040314027555379945200941/3006625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_2 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3765738907608080637226527718731078743310152739825472452540549619838587072421599826827861326188948476527762487658104181255396718063875850574708962002812188700192097901673224660956860482733248729645442207910395915390330927694708066018347362424115329 (-1043239831030755415557/240530000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_3 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3766278417697722062756249491052970888243682120984304175278702712285186940106887810516799811035695223613070553118210945643046045163168146087847161118236624241187379502058419331421617776089174784582510505387274286981264797955085271115230715372744962 (-13042366659569664216288441/3006625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_4 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3766087415549923932760553790258954019496865790751639492473532192341033233384778968998468097953708772176313246741601801162002505503839436474948742650990542962741753545094761714189019426725843421362548962460665850730809124606358660579984858909880576 (-52166819582441408471465379/12026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_5 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3766034305856843759220314346569613462395941690466084507801127579840194489035398899960024679786750129095530040033587158567857058780375998695688634807783015640472210317375697339619344847278807388266088471374788840196392781437480346320470622714310912 (-52166083237205067456515379/12026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_6 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3765787511182032809095135132981201640247242826831607859074646619028326302276447605541272089364317893472588072042181807735798982579936504436701985236858945876917637923737560088855520563626715372216486189077725746184431456827340013578238333409931520 (-26081332787194773495088497/6013250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_7 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3766122683095010844264226619967766766114124137280218866126409975367086969972586128087687868975380677534015737918085478300583588437800447575871725192509569169452719937903068012428331119988028021738560431915498321594257293397306491974804242403020930 (-52167307764680363818265379/12026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_8 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3766034149575255627387851102318098188325227976018686334278018432781174748716723142624332163974215507374635194424564449213631876469139965300640986747195475772282358828878609383489728679407430055342256938615576497849500362066619769007548999954235520 (-13041520296635806373196147/3006625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_9 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3765633808239968468671416973250190212622946156871873402094244964310352810472289212046822120100568686727857337805880141982373834389334858100648724029445896424273385903820758181720016946811906575877259562280165980000694858987402578993174099449454720 (-52160535879151018603752879/12026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_10 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3765356720983964738680442044014459341972395630703677378823254700553868703915162027323853362647576502918307572769200340385897291227124984335269714266868630371552377491191506056114766496529909572909542782580125070889029925670587438588315470788464768 (-52156697269330990634868291/12026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_11 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3765294312536381951420165721727215912607368502449602003887496806542039676094474929183851963865212768437709608076104380025450377171137235676413262040232333997644975744678704187629895880712271925526271911894629188335367737227639772838019326679826560 (-26077916286751724509082247/6013250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_12 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3766284668961253000233631952879441854034566271470564183117999432957073488492008864527821062303451004252945091969026405584665471539029506098224074881538631551237712801058992191491443996694822878359600792127847579404911743876739240775543670708220167 (-52169553011195993746240047/12026500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0360_13 : ReplayLeaf 102 9 := (decodeReplayLeaf 16 3765961087932739032629838688241087600103446979462404769383366412445387510075785924295071510200615144906752491551593369355814511808815037247561154711691326792117066597357729506216393346626179520295423226802589693121210369145266425580367889718685959 (-5216506918732414229138883/1202650000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0360 : ChartTree 102 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band1Box0360_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band1Box0360_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0360_2)
                    (.leaf leaf_relativeHlawka330Band1Box0360_3))))
              (.leaf leaf_relativeHlawka330Band1Box0360_4))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0360_5)
              (.leaf leaf_relativeHlawka330Band1Box0360_6)))
          (.leaf leaf_relativeHlawka330Band1Box0360_7))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0360_8)
            (.leaf leaf_relativeHlawka330Band1Box0360_9))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0360_10)
            (.leaf leaf_relativeHlawka330Band1Box0360_11))))
      (.leaf leaf_relativeHlawka330Band1Box0360_12))
    (.leaf leaf_relativeHlawka330Band1Box0360_13)

private def supportIndex_relativeHlawka330Band1Box0360 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0360_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0360.support (supportIndex_relativeHlawka330Band1Box0360 0 (by decide) j)).witness).Valid supportGridRelative539d160n128 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0360_through102 : ∀ j : Fin 38, ((model_relativeHlawka330Band1Box0360.support (supportIndex_relativeHlawka330Band1Box0360 64 (by decide) j)).witness).Valid supportGridRelative539d160n128 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0360 : ∀ j, ((model_relativeHlawka330Band1Box0360.support j).witness).Valid supportGridRelative539d160n128 (539/379:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0360 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0360_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0360 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0360_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0360_0_valid : leaf_relativeHlawka330Band1Box0360_0.Valid model_relativeHlawka330Band1Box0360 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0360_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_1_valid : leaf_relativeHlawka330Band1Box0360_1.Valid model_relativeHlawka330Band1Box0360 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0360_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_2_valid : leaf_relativeHlawka330Band1Box0360_2.Valid model_relativeHlawka330Band1Box0360 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0360_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_3_valid : leaf_relativeHlawka330Band1Box0360_3.Valid model_relativeHlawka330Band1Box0360 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0360_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_4_valid : leaf_relativeHlawka330Band1Box0360_4.Valid model_relativeHlawka330Band1Box0360 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0360_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_5_valid : leaf_relativeHlawka330Band1Box0360_5.Valid model_relativeHlawka330Band1Box0360 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0360_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_6_valid : leaf_relativeHlawka330Band1Box0360_6.Valid model_relativeHlawka330Band1Box0360 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0360_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_7_valid : leaf_relativeHlawka330Band1Box0360_7.Valid model_relativeHlawka330Band1Box0360 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0360_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_8_valid : leaf_relativeHlawka330Band1Box0360_8.Valid model_relativeHlawka330Band1Box0360 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0360_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_9_valid : leaf_relativeHlawka330Band1Box0360_9.Valid model_relativeHlawka330Band1Box0360 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0360_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_10_valid : leaf_relativeHlawka330Band1Box0360_10.Valid model_relativeHlawka330Band1Box0360 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0360_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_11_valid : leaf_relativeHlawka330Band1Box0360_11.Valid model_relativeHlawka330Band1Box0360 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0360_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_12_valid : leaf_relativeHlawka330Band1Box0360_12.Valid model_relativeHlawka330Band1Box0360 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0360_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0360_13_valid : leaf_relativeHlawka330Band1Box0360_13.Valid model_relativeHlawka330Band1Box0360 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0360) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0360_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0360 : tree_relativeHlawka330Band1Box0360.Valid model_relativeHlawka330Band1Box0360 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0360_0_valid,⟨leaf_relativeHlawka330Band1Box0360_1_valid,⟨leaf_relativeHlawka330Band1Box0360_2_valid,leaf_relativeHlawka330Band1Box0360_3_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0360_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0360_5_valid,leaf_relativeHlawka330Band1Box0360_6_valid⟩⟩,leaf_relativeHlawka330Band1Box0360_7_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0360_8_valid,leaf_relativeHlawka330Band1Box0360_9_valid⟩,⟨leaf_relativeHlawka330Band1Box0360_10_valid,leaf_relativeHlawka330Band1Box0360_11_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0360_12_valid⟩,leaf_relativeHlawka330Band1Box0360_13_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0360 (p : ℝ) (hpa : (1077/320 : ℝ)≤p) (hpb : p≤(539/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (551557831/450993750 : ℝ) (6541160469/3006625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0360.orders model_relativeHlawka330Band1Box0360.signs := by
    simpa only [model_relativeHlawka330Band1Box0360,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0360.orders model_relativeHlawka330Band1Box0360.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0360.orders model_relativeHlawka330Band1Box0360.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0360.caps j).Valid (1077/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0360_0_valid
    · exact cap_relativeHlawka330Band1Box0360_1_valid
    · exact cap_relativeHlawka330Band1Box0360_2_valid
    · exact cap_relativeHlawka330Band1Box0360_3_valid
    · exact cap_relativeHlawka330Band1Box0360_4_valid
    · exact cap_relativeHlawka330Band1Box0360_5_valid
    · exact cap_relativeHlawka330Band1Box0360_6_valid
    · exact cap_relativeHlawka330Band1Box0360_7_valid
    · exact cap_relativeHlawka330Band1Box0360_8_valid
  have hExtra : model_relativeHlawka330Band1Box0360.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0360.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0360,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0360.signs i (model_relativeHlawka330Band1Box0360.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0360 p (1077/320 : ℝ) (539/160:ℚ) (539/379:ℚ) supportGridRelative539d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative539d160n128,support_relativeHlawka330Band1Box0360,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0360 valid_relativeHlawka330Band1Box0360
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1077/320 : ℝ)≤p) (hb : p≤(539/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (551557831/450993750 : ℝ) (6541160469/3006625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0360 p ha hb X h he ht

#print axioms solution
