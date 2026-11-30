-- Prove2me | solution 1 for Hlawka330.b3r68
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:52:52.299023+00:00
-- url     : https://prove2.me/submissions/1092c759-64d1-47fd-86b5-e7c95b262611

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

def gridExponentsRelative2231d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109723651439, 10109723651442), (10219789992638, 10219789992641), (10330197445443, 10330197445446),
  (10440944450982, 10440944450985), (10552029469277, 10552029469280), (10663450978883, 10663450978886), (10775207476519, 10775207476522),
  (10887297476725, 10887297476728), (10999719511520, 10999719511523), (11112472130066, 11112472130069), (11225553898348, 11225553898351),
  (11338963398860, 11338963398863), (11452699230296, 11452699230299), (11566760007252, 11566760007255), (11681144359935, 11681144359938),
  (11795850933877, 11795850933880), (11910878389663, 11910878389666), (12026225402654, 12026225402657), (12141890662730, 12141890662733),
  (12257872874030, 12257872874033), (12374170754701, 12374170754704), (12490783036655, 12490783036658), (12607708465329, 12607708465332),
  (12724945799454, 12724945799457), (12842493810825, 12842493810828), (12960351284080, 12960351284083), (13078517016482, 13078517016485),
  (13196989817711, 13196989817714), (13315768509652, 13315768509655), (13434851926195, 13434851926198), (13554238913038, 13554238913041),
  (13673928327493, 13673928327496), (13793919038297, 13793919038300), (13914209925428, 13914209925431), (14034799879923, 14034799879926),
  (14155687803706, 14155687803709), (14276872609408, 14276872609411), (14398353220206, 14398353220209), (14520128569651, 14520128569654),
  (14642197601513, 14642197601516), (14764559269615, 14764559269618), (14887212537686, 14887212537689), (15010156379206, 15010156379209),
  (15133389777255, 15133389777258), (15256911724373, 15256911724376), (15380721222414, 15380721222417), (15504817282411, 15504817282414),
  (15629198924432, 15629198924435), (15753865177455, 15753865177458), (15878815079232, 15878815079235), (16004047676162, 16004047676165),
  (16129562023166, 16129562023169), (16255357183562, 16255357183565), (16381432228948, 16381432228951), (16507786239078, 16507786239081),
  (16634418301754, 16634418301757), (16761327512703, 16761327512706), (16888512975474, 16888512975477), (17015973801323, 17015973801326),
  (17143709109108, 17143709109111), (17271718025185, 17271718025188), (17399999683300, 17399999683303), (17528553224495, 17528553224498),
  (17657377797004, 17657377797007), (17786472556155, 17786472556158), (17915836664278, 17915836664281), (18045469290607, 18045469290610),
  (18175369611192, 18175369611195), (18305536808805, 18305536808808), (18435970072854, 18435970072857), (18566668599295, 18566668599298),
  (18697631590545, 18697631590548), (18828858255399, 18828858255402), (18960347808949, 18960347808952), (19092099472500, 19092099472503),
  (19224112473494, 19224112473497), (19356386045427, 19356386045430), (19488919427778, 19488919427781), (19621711865928, 19621711865931),
  (19754762611089, 19754762611092), (19888070920232, 19888070920235), (20021636056011, 20021636056014), (20155457286697, 20155457286700),
  (20289533886107, 20289533886110), (20423865133536, 20423865133539), (20558450313691, 20558450313694), (20693288716623, 20693288716626),
  (20828379637665, 20828379637668), (20963722377366, 20963722377369), (21099316241433, 21099316241436), (21235160540662, 21235160540665),
  (21371254590885, 21371254590888), (21507597712905, 21507597712908), (21644189232443, 21644189232446), (21781028480073, 21781028480076),
  (21918114791173, 21918114791176), (22055447505866, 22055447505869), (22193025968962, 22193025968965), (22330849529909, 22330849529912),
  (22468917542740, 22468917542743), (22607229366015, 22607229366018), (22745784362775, 22745784362778), (22884581900491, 22884581900494),
  (23023621351011, 23023621351014), (23162902090514, 23162902090517), (23302423499458, 23302423499461), (23442184962537, 23442184962540),
  (23582185868633, 23582185868636), (23722425610767, 23722425610770), (23862903586055, 23862903586058), (24003619195666, 24003619195669),
  (24144571844774, 24144571844777), (24285760942516, 24285760942519), (24427185901950, 24427185901953), (24568846140013, 24568846140016),
  (24710741077479, 24710741077482), (24852870138917, 24852870138920), (24995232752651, 24995232752654), (25137828350723, 25137828350726),
  (25280656368852, 25280656368855), (25423716246392, 25423716246395), (25567007426302, 25567007426305), (25710529355100, 25710529355103),
  (25854281482833, 25854281482836), (25998263263036, 25998263263039), (26142474152697, 26142474152700), (26286913612226, 26286913612229),
  (26431581105412, 26431581105415)
]

def supportGridRelative2231d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2231d640n128[i.val]!⟩

theorem supportGridValidRelative2231d640n128 : supportGridRelative2231d640n128.Valid (2231/1591:ℚ) (2231/1591:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (223/64 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1100483589301/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1505693468791/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6100483589301/5000000000000 : ℝ) ^ (223/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6100483589301/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(223/64:ℚ)) ⟨6100483589301, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13706660647393/10000000000000 : ℝ) ^ (223/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13706660647393/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(223/64:ℚ)) ⟨13706660647393, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (223/64 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1949234537/1538700000:ℚ),(2694759153/1282250000:ℚ),(727283/1000000:ℚ),(1100483589301/5000000000000:ℚ),(1505693468791/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0680_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(81869/50000000:ℚ),(81869/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_0_valid : cap_relativeHlawka330Band3Box0680_0.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_0) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0680_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(29267/100000000:ℚ),(81869/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_1_valid : cap_relativeHlawka330Band3Box0680_1.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_1) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0680_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998319106863/10000000000000:ℚ),(29821/10000000:ℚ),(163731/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_2_valid : cap_relativeHlawka330Band3Box0680_2.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_2) (p:=(223/64:ℚ)) (caps:=![⟨(127474827/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0680_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981245882221/10000000000000:ℚ),(416017/25000000:ℚ),(32731/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_3_valid : cap_relativeHlawka330Band3Box0680_3.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_3) (p:=(223/64:ℚ)) (caps:=![⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0680_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981245882221/10000000000000:ℚ),(32731/20000000:ℚ),(416017/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_4_valid : cap_relativeHlawka330Band3Box0680_4.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_4) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0680_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(913903/100000000:ℚ),(81869/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_5_valid : cap_relativeHlawka330Band3Box0680_5.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_5) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0680_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(81869/50000000:ℚ),(913903/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_6_valid : cap_relativeHlawka330Band3Box0680_6.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_6) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0680_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(249531147189/250000000000:ℚ),(5709/625000:ℚ),(416017/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_7_valid : cap_relativeHlawka330Band3Box0680_7.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_7) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0680_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(498125590003/500000000000:ℚ),(66529/4000000:ℚ),(66529/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_8_valid : cap_relativeHlawka330Band3Box0680_8.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_8) (p:=(223/64:ℚ)) (caps:=![⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0680_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(249531147189/250000000000:ℚ),(416017/25000000:ℚ),(5709/625000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_9_valid : cap_relativeHlawka330Band3Box0680_9.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_9) (p:=(223/64:ℚ)) (caps:=![⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0680_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000159/10000000000000:ℚ),(913903/100000000:ℚ),(913903/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0680_10_valid : cap_relativeHlawka330Band3Box0680_10.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0680_10) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0680 : ChartReplay 128 125 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2231d640n128 (by decide) (2231/1591:ℚ) 31422407147961191192084187661755314917228018501528622349080113590898041464759451250831188665023255136395029342189239071023328976633208010387570711782369315259290808136889060739071645236531394098151178343616859838124140347524118790737105197242601580863308124050373717389749679229167515536581044288116944853335647851585005062464171031975176760728555539723413809312697580616877483870314765733829482746362199414672645081606355777004870557544214173568949198442462797921764926074849722687827777123605629094618437185161050487889493479721620438629617585827135178554072551033696189155842937899393972313079486984177612977807376723400885935432917861031527941486546045602092309277524774974037414723228689825468427476508809021613952176224345019003138589462495140425593033999862180386223868805078887975480326346671538556445061413802990365933955869997044216975166624281266679299154919193174263353001817755296545582415580646774662084084149196177329163871831385930017207516828349804129651191165019932894105021764870445340811611021706700460880464250170136142263000288388755799668786179244610590754386663546220289313425011364165317871722157170389590914955387114494425110061302202768825011768409747098367631946543075428756396625560884228694125904023832376201589814421997565361591412141120179177387160491644968967547525927230143251844724393059868968540469033727482626071439475094785776774442789651908546321282567588044636976085001662427401573402568126882369319260826255739914329631154701037925540349266450160047054738819356098583467872377818670431258556771771500705391650668666922953807471411082466244364458737236575359767803079267541529793325814850207948400392073170626466104713593237461473081549363750644546722329457099189295575087029808433342426717865920794026169532083249855020652458305790620716721768594573038604541763814889047221382974713553224881567823466719861558791480686944343249740138174824153108313261672938305224813656762382345376284876045594830897737263186990320486124762943022419002350102290649527424587045083365748934063974734174088136045002462422139624213960395612719709196952134528270212963820749534946784828246515678666379728343475354334949410619985663606219595639687656284800913573929179622170166670082335311890403998932475603300623549577086716303420138832153742884629793865309584427999197905106705912873660456810660812605361062736338879400904924538628984141498196757488038680552532672840985972627753777967498576639044114763128164370966192390696660648153142761621633194395708160809716425191405027632935964680990566946190240458631772036156014701446029616564814255365507392530944709439883483909876399510845092005304294065604492569992300544023854232113233501874508011752688476833748591204068969097104857005554442447782570894707880652912555760929003685515552793559829085121430637805804380676225181568703753757089303567457032284372031656250403342529930529609352838619715731858014298280797693046482619285576295108762630861944301941281687205876294148457873828659848159613798034197292707983081967665361164117608398679366129647305160196017464623394997729851114241742365583106723874118201251736261081287727820151955874743707130596538005833357076709568865698799106093993033462716494692200151694393768397973029111409451708049407466177232191871897417 j.val
  caps := ![cap_relativeHlawka330Band3Box0680_0,cap_relativeHlawka330Band3Box0680_1,cap_relativeHlawka330Band3Box0680_2,cap_relativeHlawka330Band3Box0680_3,cap_relativeHlawka330Band3Box0680_4,cap_relativeHlawka330Band3Box0680_5,cap_relativeHlawka330Band3Box0680_6,cap_relativeHlawka330Band3Box0680_7,cap_relativeHlawka330Band3Box0680_8,cap_relativeHlawka330Band3Box0680_9,cap_relativeHlawka330Band3Box0680_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0680_0 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3992871248812884654475905018173819092102240125154766000430805956180611375794219817368941182134693400758787709486864145432354790342198430068817800315392026730146472521398161237295215770578007340989483053498181262079486109176713381617626496310055168 (-1179377169566506730336807/256450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_1 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3992718900311252555947195962974572569568611617203519757563087220653255497370978977694550620742119755144222387442060626173039898044870877179261121516583222342195801524154539043155776687180396454504977065925703708995934290002172369284647571932975360 (-11793321558063488817040641/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_2 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994585579695419699325882990278333069047534031118078501502252650050489622448441078852947548617386962158418509810068016547744072544352972121957294603603729949573598412512082898890621418637811051995364504749384930179411314845032342660113210229788928 (-11798835101458560195879177/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_3 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994404709803927477583906080383440748530270310606613649484889065770990552507782889372338445788487705071936144250070672902647488613471885281594655915048275018822495463170562293537468458773260576250049728445074970296022235226103587501809310766338304 (-11798301019941478673531127/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_4 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994400281825593043222434548951517042671240357100672634047811358652122926679772459247924230661487990733403618911916312064447517454114591200464916484679040797006297490685240535520921690627060224025214775820744066193328117040561842738336575919362304 (-2949571996041047377411773/641125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_5 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994252960381716444289193151189946617754188437577120055428258994644390883691629031229475039957225174624339571551009653780897963896331093672786219396113670345608265470652363266485689419215265187985199109199452039254574511095074157333436519539675392 (-2359570548735743456426807/512900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_6 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3993361087404387574924474575458243364095957097660036923027066498168439848885591853521455679013740585682190942657989732192917923143064849956621914163010120971191261098053274910812358996038743361867638854759131651917595052504392904317414700751589506 (-11795218460942505450731127/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_7 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3993202070888322353374396757383505815067504114173884188931104797958100772486910993865471887319859672977696078416544371121530578676549960888380157223151370172932656029770817880329299964198797319392524791038468489524000173875127028434084803224948866 (-11794748713912071258460149/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_8 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994147652638153497579130569612988821701243302981054784623489326242130368882015282950911643493060567957421081766710285819531986975630144004074815398457761829490416949622051248180462456274620699997054813352031478465645130458544580931443765238960390 (-1179754172441302991271459/256450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_9 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994078445941481646133696359664390054780488449804851507377698408648363884749362435855563734846362234400441444978383861518027867086057231029780683139909998067126319574848367943769919987586817257512331270938501444337985470859504376178146332438040838 (-1179733728460713705831459/256450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_10 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3982793847344156080807859077795753903303035971193974292935626676349509020635352688884928282003992832925800501575458214249783369122227361070491258855556507309674023515187721754197892009830867555360287928092030003268353172298963356526141723100975366 (-2352801195607331290856111/512900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_11 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3993605772277756627957829126510221559556872732602294464442199374419424990132413350825208503960068109836789184805156609596345214461600960032582337995655010493314072644878931843726870044154604297778628035438723978667640144698762744300326594311766144 (-2359188231898767771416807/512900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_12 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3992347861773766675570081751160936496864955131027836692623653634696387356538564260888606720956591633940775865258935914227341894843635038443328370626117505578972492709454253728959481919902160024808620037299466058739117023219468001687452355732979840 (-1179222564836934111302709/256450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_13 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994521452150365380579611637106141312004092503347285856706322477770964566395913882381637167455518159804153434325822672539636952721273261001415822209582737154920386258306642817349454920700988893477089840745100917892143930208296131905795217382645888 (-2949661473475691254073403/641125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_14 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994372802312988968784450351657353911292808497083729093199992085746501108086429879329869782577568970969129183463887357605527763416941753831029386780880142082930028966367859932049444277066899058287486499224806977440677654593651060215769216479461504 (-2949551665461670271048403/641125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_15 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994340530165011501484882428153483850625013717761216671867590108651729180582514540634040922783932497395421515583162021488099430674511157830862261074002642863730112305648237976473568833920778391311419822114596714876620165836172170235038573381865600 (-11798111440795528666709577/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_16 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994426276663109109371131177647348558181840802843739271071708515877734644949450353760652943471120533046559646671594420284896186197723987739031334137823041250994770149263358326556941154214812181906737584764663354856015867187021283945477742860046601 (-235967294778095336979/51290000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0680_17 : ReplayLeaf 125 11 := (decodeReplayLeaf 16 3994480897078209367427477626162430156399245660512836666954052471249375275609980632183799813658547966154501649149109464409305098106396893937746014550650594240781132467895020762000431505243063206884287007971676134069023594539107297985057002374066304 (-11798526125671097116571403/2564500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0680 : ChartTree 125 11 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0680_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0680_1)
                  (.leaf leaf_relativeHlawka330Band3Box0680_2)))
              (.leaf leaf_relativeHlawka330Band3Box0680_3))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0680_4)
              (.leaf leaf_relativeHlawka330Band3Box0680_5)))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0680_6)
            (.leaf leaf_relativeHlawka330Band3Box0680_7)))
        (.leaf leaf_relativeHlawka330Band3Box0680_8))
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band3Box0680_9)
        (.leaf leaf_relativeHlawka330Band3Box0680_10)))
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0680_11)
              (.leaf leaf_relativeHlawka330Band3Box0680_12))
            (.leaf leaf_relativeHlawka330Band3Box0680_13))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0680_14)
            (.leaf leaf_relativeHlawka330Band3Box0680_15)))
        (.leaf leaf_relativeHlawka330Band3Box0680_16))
      (.leaf leaf_relativeHlawka330Band3Box0680_17))

private def supportIndex_relativeHlawka330Band3Box0680 {n : ℕ} (start : ℕ) (h : start+n≤125)
    (j : Fin n) : Fin 125 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0680_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0680.support (supportIndex_relativeHlawka330Band3Box0680 0 (by decide) j)).witness).Valid supportGridRelative2231d640n128 (2231/1591:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0680_through125 : ∀ j : Fin 61, ((model_relativeHlawka330Band3Box0680.support (supportIndex_relativeHlawka330Band3Box0680 64 (by decide) j)).witness).Valid supportGridRelative2231d640n128 (2231/1591:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0680 : ∀ j, ((model_relativeHlawka330Band3Box0680.support j).witness).Valid supportGridRelative2231d640n128 (2231/1591:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0680 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0680_through64 a
    rwa [hEq] at hValid
  by_cases ht125 : j.val<125
  · let a : Fin 61 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0680 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0680_through125 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0680_0_valid : leaf_relativeHlawka330Band3Box0680_0.Valid model_relativeHlawka330Band3Box0680 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0680_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_1_valid : leaf_relativeHlawka330Band3Box0680_1.Valid model_relativeHlawka330Band3Box0680 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0680_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_2_valid : leaf_relativeHlawka330Band3Box0680_2.Valid model_relativeHlawka330Band3Box0680 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0680_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_3_valid : leaf_relativeHlawka330Band3Box0680_3.Valid model_relativeHlawka330Band3Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0680_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_4_valid : leaf_relativeHlawka330Band3Box0680_4.Valid model_relativeHlawka330Band3Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0680_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_5_valid : leaf_relativeHlawka330Band3Box0680_5.Valid model_relativeHlawka330Band3Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0680_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_6_valid : leaf_relativeHlawka330Band3Box0680_6.Valid model_relativeHlawka330Band3Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0680_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_7_valid : leaf_relativeHlawka330Band3Box0680_7.Valid model_relativeHlawka330Band3Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0680_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_8_valid : leaf_relativeHlawka330Band3Box0680_8.Valid model_relativeHlawka330Band3Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0680_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_9_valid : leaf_relativeHlawka330Band3Box0680_9.Valid model_relativeHlawka330Band3Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0680_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_10_valid : leaf_relativeHlawka330Band3Box0680_10.Valid model_relativeHlawka330Band3Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0680_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_11_valid : leaf_relativeHlawka330Band3Box0680_11.Valid model_relativeHlawka330Band3Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0680_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_12_valid : leaf_relativeHlawka330Band3Box0680_12.Valid model_relativeHlawka330Band3Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0680_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_13_valid : leaf_relativeHlawka330Band3Box0680_13.Valid model_relativeHlawka330Band3Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0680_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_14_valid : leaf_relativeHlawka330Band3Box0680_14.Valid model_relativeHlawka330Band3Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0680_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_15_valid : leaf_relativeHlawka330Band3Box0680_15.Valid model_relativeHlawka330Band3Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0680_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_16_valid : leaf_relativeHlawka330Band3Box0680_16.Valid model_relativeHlawka330Band3Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0680_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0680_17_valid : leaf_relativeHlawka330Band3Box0680_17.Valid model_relativeHlawka330Band3Box0680 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0680) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0680_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0680 : tree_relativeHlawka330Band3Box0680.Valid model_relativeHlawka330Band3Box0680 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0680_0_valid,⟨leaf_relativeHlawka330Band3Box0680_1_valid,leaf_relativeHlawka330Band3Box0680_2_valid⟩⟩,leaf_relativeHlawka330Band3Box0680_3_valid⟩,⟨leaf_relativeHlawka330Band3Box0680_4_valid,leaf_relativeHlawka330Band3Box0680_5_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0680_6_valid,leaf_relativeHlawka330Band3Box0680_7_valid⟩⟩,leaf_relativeHlawka330Band3Box0680_8_valid⟩,⟨leaf_relativeHlawka330Band3Box0680_9_valid,leaf_relativeHlawka330Band3Box0680_10_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0680_11_valid,leaf_relativeHlawka330Band3Box0680_12_valid⟩,leaf_relativeHlawka330Band3Box0680_13_valid⟩,⟨leaf_relativeHlawka330Band3Box0680_14_valid,leaf_relativeHlawka330Band3Box0680_15_valid⟩⟩,leaf_relativeHlawka330Band3Box0680_16_valid⟩,leaf_relativeHlawka330Band3Box0680_17_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0680 (p : ℝ) (hpa : (223/64 : ℝ)≤p) (hpb : p≤(2231/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1949234537/1538700000 : ℝ) (2694759153/1282250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0680.orders model_relativeHlawka330Band3Box0680.signs := by
    simpa only [model_relativeHlawka330Band3Box0680,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0680.orders model_relativeHlawka330Band3Box0680.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0680.orders model_relativeHlawka330Band3Box0680.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0680.caps j).Valid (223/64 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0680_0_valid
    · exact cap_relativeHlawka330Band3Box0680_1_valid
    · exact cap_relativeHlawka330Band3Box0680_2_valid
    · exact cap_relativeHlawka330Band3Box0680_3_valid
    · exact cap_relativeHlawka330Band3Box0680_4_valid
    · exact cap_relativeHlawka330Band3Box0680_5_valid
    · exact cap_relativeHlawka330Band3Box0680_6_valid
    · exact cap_relativeHlawka330Band3Box0680_7_valid
    · exact cap_relativeHlawka330Band3Box0680_8_valid
    · exact cap_relativeHlawka330Band3Box0680_9_valid
    · exact cap_relativeHlawka330Band3Box0680_10_valid
  have hExtra : model_relativeHlawka330Band3Box0680.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0680.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0680,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0680.signs i (model_relativeHlawka330Band3Box0680.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0680 p (223/64 : ℝ) (2231/640:ℚ) (2231/1591:ℚ) supportGridRelative2231d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2231d640n128,support_relativeHlawka330Band3Box0680,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0680 valid_relativeHlawka330Band3Box0680
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (223/64 : ℝ)≤p) (hb : p≤(2231/640 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1949234537/1538700000 : ℝ) (2694759153/1282250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0680 p ha hb X h he ht

#print axioms solution
