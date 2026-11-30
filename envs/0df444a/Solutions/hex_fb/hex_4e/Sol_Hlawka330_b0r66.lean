-- Prove2me | solution 1 for Hlawka330.b0r66
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:34:56.976478+00:00
-- url     : https://prove2.me/submissions/6cdeecdb-63a9-48ec-aa6d-fe17da2853ee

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

def gridExponentsRelative67d20n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111554527227, 10111554527230), (10223477649556, 10223477649559), (10335767735467, 10335767735470),
  (10448423173084, 10448423173087), (10561442369790, 10561442369793), (10674823751849, 10674823751852), (10788565764050, 10788565764053),
  (10902666869347, 10902666869350), (11017125548516, 11017125548519), (11131940299822, 11131940299825), (11247109638690, 11247109638693),
  (11362632097386, 11362632097389), (11478506224710, 11478506224713), (11594730585690, 11594730585693), (11711303761289, 11711303761292),
  (11828224348120, 11828224348123), (11945490958160, 11945490958163), (12063102218483, 12063102218486), (12181056770988, 12181056770991),
  (12299353272145, 12299353272148), (12417990392736, 12417990392739), (12536966817608, 12536966817611), (12656281245433, 12656281245436),
  (12775932388473, 12775932388476), (12895918972347, 12895918972350), (13016239735805, 13016239735808), (13136893430512, 13136893430515),
  (13257878820831, 13257878820834), (13379194683611, 13379194683614), (13500839807988, 13500839807991), (13622812995178, 13622812995181),
  (13745113058283, 13745113058286), (13867738822104, 13867738822107), (13990689122948, 13990689122951), (14113962808445, 14113962808448),
  (14237558737375, 14237558737378), (14361475779485, 14361475779488), (14485712815324, 14485712815327), (14610268736070, 14610268736073),
  (14735142443371, 14735142443374), (14860332849180, 14860332849183), (14985838875600, 14985838875603), (15111659454730, 15111659454733),
  (15237793528514, 15237793528517), (15364240048593, 15364240048596), (15490997976162, 15490997976165), (15618066281827, 15618066281830),
  (15745443945467, 15745443945470), (15873129956097, 15873129956100), (16001123311737, 16001123311740), (16129423019281, 16129423019284),
  (16258028094367, 16258028094370), (16386937561256, 16386937561259), (16516150452704, 16516150452707), (16645665809848, 16645665809851),
  (16775482682082, 16775482682085), (16905600126943, 16905600126946), (17036017210001, 17036017210004), (17166733004743, 17166733004746),
  (17297746592466, 17297746592469), (17429057062172, 17429057062175), (17560663510457, 17560663510460), (17692565041416, 17692565041419),
  (17824760766533, 17824760766536), (17957249804591, 17957249804594), (18090031281565, 18090031281568), (18223104330536, 18223104330539),
  (18356468091590, 18356468091593), (18490121711728, 18490121711731), (18624064344776, 18624064344779), (18758295151297, 18758295151300),
  (18892813298502, 18892813298505), (19027617960165, 19027617960168), (19162708316539, 19162708316542), (19298083554274, 19298083554277),
  (19433742866335, 19433742866338), (19569685451919, 19569685451922), (19705910516385, 19705910516388), (19842417271169, 19842417271172),
  (19979204933711, 19979204933714), (20116272727381, 20116272727384), (20253619881407, 20253619881410), (20391245630800, 20391245630803),
  (20529149216286, 20529149216289), (20667329884236, 20667329884239), (20805786886596, 20805786886599), (20944519480822, 20944519480825),
  (21083526929815, 21083526929818), (21222808501851, 21222808501854), (21362363470522, 21362363470525), (21502191114672, 21502191114675),
  (21642290718334, 21642290718337), (21782661570669, 21782661570672), (21923302965910, 21923302965913), (22064214203298, 22064214203301),
  (22205394587026, 22205394587029), (22346843426185, 22346843426188), (22488560034703, 22488560034706), (22630543731293, 22630543731296),
  (22772793839397, 22772793839400), (22915309687136, 22915309687139), (23058090607252, 23058090607255), (23201135937060, 23201135937063),
  (23344445018396, 23344445018399), (23488017197568, 23488017197571), (23631851825303, 23631851825306), (23775948256702, 23775948256705),
  (23920305851190, 23920305851193), (24064923972471, 24064923972474), (24209801988478, 24209801988481), (24354939271331, 24354939271334),
  (24500335197289, 24500335197292), (24645989146705, 24645989146708), (24791900503988, 24791900503991), (24938068657551, 24938068657554),
  (25084492999777, 25084492999780), (25231172926971, 25231172926974), (25378107839321, 25378107839324), (25525297140858, 25525297140861),
  (25672740239415, 25672740239418), (25820436546589, 25820436546592), (25968385477698, 25968385477701), (26116586451748, 26116586451751),
  (26265038891391, 26265038891394), (26413742222891, 26413742222894), (26562695876083, 26562695876086), (26711899284341, 26711899284344),
  (26861351884541, 26861351884544)
]

def supportGridRelative67d20n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative67d20n128[i.val]!⟩

theorem supportGridValidRelative67d20n128 : supportGridRelative67d20n128.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (133/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1158931039239/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1597519321507/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6158931039239/5000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6158931039239/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(133/40:ℚ)) ⟨6158931039239, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2783076279997/2000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2783076279997/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(133/40:ℚ)) ⟨2783076279997, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (133/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(176732719/146300000:ℚ),(645793089/292600000:ℚ),(22401/31250:ℚ),(1158931039239/5000000000000:ℚ),(1597519321507/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0660_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(119493/50000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0660_0_valid : cap_relativeHlawka330Band0Box0660_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0660_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0660_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(119493/50000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0660_1_valid : cap_relativeHlawka330Band0Box0660_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0660_1) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0660_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(238821/100000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0660_2_valid : cap_relativeHlawka330Band0Box0660_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0660_2) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0660_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0660_3_valid : cap_relativeHlawka330Band0Box0660_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0660_3) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0660_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0660_4_valid : cap_relativeHlawka330Band0Box0660_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0660_4) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0660_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(298231/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0660_5_valid : cap_relativeHlawka330Band0Box0660_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0660_5) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0660_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(298231/25000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0660_6_valid : cap_relativeHlawka330Band0Box0660_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0660_6) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0660_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2488074228493/2500000000000:ℚ),(2147027/100000000:ℚ),(2147027/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0660_7_valid : cap_relativeHlawka330Band0Box0660_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0660_7) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0660 : ChartReplay 128 79 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative67d20n128 (by decide) (67/47:ℚ) 92200488840493990253182965740313662796260353988551650573819914051119519452690794139684030437521509416146778332668492643203542104439889228208912811405125842777874763258623033911306377777619881761896349543659239574183324060954391392924909670681848397902802779651024511364652541357947726381477227792973943634378143986198151606075352605210874439078381940044191254649453749408628322732749716790475080507690571993276635917230691758835265208727067554069802318416721950138495656345483332129099255894145711290728139153345662188391212434042311941788725054970285273542430975502870126481478214963059091175394426295011343705246083290586930498510062113729189827423438538199467917325177490566827688879577438878162681338811907221710571768566796330625188418167392876967301664218061352501958955204597384586884715297403958681338828285570915698295806900718451834205822230448565995777311401697474772811672503396347596155701967843004735750282778797500341288729175432507501093771342762704996418664027244370694307423202991100154640798179939747755829753522492705282800589785105632088326198233234681209381663642352982502859945369933741066769590736803789784714896469839865212301860745354752069243716750985265204661000296168823048906484836970425666458752339846420747578748579223565418156096476471314068751068805940839054453730884803707701289470121212020393611676870272938468557794544926780030724458189260017876612560545110669538026433465105347554733767624557511695368492121876860495115148500504684771979869115086633508386108020417940105910519862595068423968189526738361216334680335580169350889325897008287793455095786350614430697691743414756512042318284702845749427708943120669252289067679643687989503957234654368800712286298696444485954141784315780218150421598290191744489459228566169194954877870211385389317020418487285538198182308331138032376226734038347451352155805546806773937874771972401768963212379507463126083555028072964224802673466493158940754522066024512507664871778718703990441266739936798581234825228513070095817735268809601260663667734831884556672882860354137 j.val
  caps := ![cap_relativeHlawka330Band0Box0660_0,cap_relativeHlawka330Band0Box0660_1,cap_relativeHlawka330Band0Box0660_2,cap_relativeHlawka330Band0Box0660_3,cap_relativeHlawka330Band0Box0660_4,cap_relativeHlawka330Band0Box0660_5,cap_relativeHlawka330Band0Box0660_6,cap_relativeHlawka330Band0Box0660_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0660_0 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3687281981866629710402229529402646825640720592959928702638237157596901451365232881257821147914462423100590933476897820503929450321378485137398012425914795975292255926884786731948532804703508202471478858602449668303033869166110927550555522703618177 (-621320061250888862662257/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_1 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3687281643256521790539946885280988515918866557525249126860975185139059062045072078672907871971643569164948363054333074694685012942312343591620078219017833509322295243246627898562834659863022387128069237198973611445383039948074801403813158008471681 (-621320020924920336997743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_2 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3687924715945324015136370360357507161128874272181632959176932689181322072601395794621661019371279368979278062437067944646078766663667564247102767657348593300754043013214087646406910929975600751572472225838003936389649264656416579906344335768264833 (-621428361363024980487411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_3 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3678899219800313614451323529863396659571111241872953213073029972217207037004188782353459994459232492177427227942467233442409587101778261279229752237365384977817034915611909121492083498732648247727296381851450533863572506114795299780381776642969729 (-30995376450236795859/7315000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_4 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3687584074176757057345538266496915998279309331278424802947531337929670994719743709350587348572357456298889510362875536640123819966478523788657091706254752537013289951214452055799138511022299818291648096920867613276686433084100305657358849126404225 (-310685481640841694812577/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_5 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3687583787660511907741589222096186543163013012061205784859474814090594868918376462070180340642136602248600435728346977000046646761201233617560588582558945793350585964466653197123006805549800702538898309152084273239897846421546975047740280432500865 (-12427418283928180761/2926000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_6 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3681096851494575095173248003516860572465143821508045210138754617467304135900970823810491219450790563739258707873947432107517642013751434935035243807150058259280183275954961577473301906424667742240104319139134704105272682636826336847455383781380225 (-31013892474689884329/7315000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_7 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3687286383798033063029301133696762758467558999406351557387365362167449640569105713046673235157349501188175189260342164147654007092078671684750449191629708773765132360094412728277122585278422986796704280636109251935226907157077889511295553755259008 (-155330199465983445295083/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_8 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3685791602500086950537202316108658398644989782829251672525570677422664999348876167172208740364023354583354011844813811205623820769075529440163153756180942754634624827745863545146832339567894400972952371697673834454445129862452412295898523737219200 (-621068929905099356042589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_9 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3687522707606429832116716729000393973345047903734110950825605105346503952322567907422794832903814424586522584693337083227620762804690517443518819772392975578688829602037221569773024211235437419721589563997831520146231703312469628208075199623663879 (-310680320418517979212743/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_10 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3686630261596610236743504009182448221005872432579133086612557276139415865941863115648429841123842567200743807745505045120780456891159552475023972700263421896153614334952962102003006329727201354061190973154016444203865300523921011051619687395954951 (-621210251220367295127021/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_11 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3680605397993326986064216352022625037449774406883853484167090009188923855345611181717926823134327127475111684309162676250420818132827796750370343261040543587049132553458378861437962858926824176664691000981167055541214241520154154114278220562108679 (-310097517245650303834971/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_12 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3683788697664811234240353893223693320420930747180803840403376956238444223278429337239566445068081672348943281328628023839823811228889356774939250876195848344865216595417385022223115585905236731205726072150877449852145529373924804408072112964833541 (-62073142899605173629/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_13 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3687608636433047084736640656094091567747337355459278678314633006706734547739218894839392105745362342790705591946855177039784233345655593671713729200967469225887155456288533908577829394346585983008805666325226696419122810963707220368602544573825152 (-3106875553333465971/731500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_14 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3686638804990102140631944544007473189743319915562929000725676414135458872038065629838468150858152138656589834413560635018044720617292367300257807941720807574310064623720747220601997451946031369474741739670230955617969666091971886482575414734819591 (-621211675389411457227411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_15 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3686630105315021689984991550740085979481394188282611560972320460174290253244776865360852751196170644324339885661764213297652635920606005747674184654902859938201581992022074634738308471202472271201210738746253313815781023807885062654769943639429383 (-621210229383729773967021/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_16 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3681813142107481716460083618848447141979555495033749606823957170341878782587242142718478574684936487968619539988375211680860125657881107645657031625948444709519041862872448065577319199807562408292669649556908399395959512351618536810159877773267207 (-620398537847112841327353/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0660_17 : ReplayLeaf 79 8 := (decodeReplayLeaf 16 3685036658241014251743105951510894618794045453675590495226490668049412779384027726087581405345777757094305516889811758636825406431107508986981116224533093373343748468103632046912963370950928534744054709407948071868271909264611886522608631155986693 (-620941714162709332832589/146300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0660 : ChartTree 79 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0660_0)
            (.leaf leaf_relativeHlawka330Band0Box0660_1))
          (.leaf leaf_relativeHlawka330Band0Box0660_2))
        (.leaf leaf_relativeHlawka330Band0Box0660_3))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0660_4)
          (.leaf leaf_relativeHlawka330Band0Box0660_5))
        (.leaf leaf_relativeHlawka330Band0Box0660_6)))
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0660_7)
            (.leaf leaf_relativeHlawka330Band0Box0660_8))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0660_9)
              (.leaf leaf_relativeHlawka330Band0Box0660_10))
            (.leaf leaf_relativeHlawka330Band0Box0660_11)))
        (.leaf leaf_relativeHlawka330Band0Box0660_12))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0660_13)
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0660_14)
              (.leaf leaf_relativeHlawka330Band0Box0660_15))
            (.leaf leaf_relativeHlawka330Band0Box0660_16)))
        (.leaf leaf_relativeHlawka330Band0Box0660_17)))

private def supportIndex_relativeHlawka330Band0Box0660 {n : ℕ} (start : ℕ) (h : start+n≤79)
    (j : Fin n) : Fin 79 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0660_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0660.support (supportIndex_relativeHlawka330Band0Box0660 0 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0660_through79 : ∀ j : Fin 15, ((model_relativeHlawka330Band0Box0660.support (supportIndex_relativeHlawka330Band0Box0660 64 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0660 : ∀ j, ((model_relativeHlawka330Band0Box0660.support j).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0660 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0660_through64 a
    rwa [hEq] at hValid
  by_cases ht79 : j.val<79
  · let a : Fin 15 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0660 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0660_through79 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0660_0_valid : leaf_relativeHlawka330Band0Box0660_0.Valid model_relativeHlawka330Band0Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0660_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_1_valid : leaf_relativeHlawka330Band0Box0660_1.Valid model_relativeHlawka330Band0Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0660_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_2_valid : leaf_relativeHlawka330Band0Box0660_2.Valid model_relativeHlawka330Band0Box0660 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0660_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_3_valid : leaf_relativeHlawka330Band0Box0660_3.Valid model_relativeHlawka330Band0Box0660 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0660_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_4_valid : leaf_relativeHlawka330Band0Box0660_4.Valid model_relativeHlawka330Band0Box0660 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0660_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_5_valid : leaf_relativeHlawka330Band0Box0660_5.Valid model_relativeHlawka330Band0Box0660 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0660_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_6_valid : leaf_relativeHlawka330Band0Box0660_6.Valid model_relativeHlawka330Band0Box0660 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0660_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_7_valid : leaf_relativeHlawka330Band0Box0660_7.Valid model_relativeHlawka330Band0Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0660_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_8_valid : leaf_relativeHlawka330Band0Box0660_8.Valid model_relativeHlawka330Band0Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0660_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_9_valid : leaf_relativeHlawka330Band0Box0660_9.Valid model_relativeHlawka330Band0Box0660 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band0Box0660_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_10_valid : leaf_relativeHlawka330Band0Box0660_10.Valid model_relativeHlawka330Band0Box0660 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0660_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_11_valid : leaf_relativeHlawka330Band0Box0660_11.Valid model_relativeHlawka330Band0Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0660_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_12_valid : leaf_relativeHlawka330Band0Box0660_12.Valid model_relativeHlawka330Band0Box0660 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0660_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_13_valid : leaf_relativeHlawka330Band0Box0660_13.Valid model_relativeHlawka330Band0Box0660 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0660_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_14_valid : leaf_relativeHlawka330Band0Box0660_14.Valid model_relativeHlawka330Band0Box0660 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0660_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_15_valid : leaf_relativeHlawka330Band0Box0660_15.Valid model_relativeHlawka330Band0Box0660 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0660_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_16_valid : leaf_relativeHlawka330Band0Box0660_16.Valid model_relativeHlawka330Band0Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0660_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0660_17_valid : leaf_relativeHlawka330Band0Box0660_17.Valid model_relativeHlawka330Band0Box0660 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0660_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0660 : tree_relativeHlawka330Band0Box0660.Valid model_relativeHlawka330Band0Box0660 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0660_0_valid,leaf_relativeHlawka330Band0Box0660_1_valid⟩,leaf_relativeHlawka330Band0Box0660_2_valid⟩,leaf_relativeHlawka330Band0Box0660_3_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0660_4_valid,leaf_relativeHlawka330Band0Box0660_5_valid⟩,leaf_relativeHlawka330Band0Box0660_6_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0660_7_valid,leaf_relativeHlawka330Band0Box0660_8_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0660_9_valid,leaf_relativeHlawka330Band0Box0660_10_valid⟩,leaf_relativeHlawka330Band0Box0660_11_valid⟩⟩,leaf_relativeHlawka330Band0Box0660_12_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0660_13_valid,⟨⟨leaf_relativeHlawka330Band0Box0660_14_valid,leaf_relativeHlawka330Band0Box0660_15_valid⟩,leaf_relativeHlawka330Band0Box0660_16_valid⟩⟩,leaf_relativeHlawka330Band0Box0660_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0660 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0660.orders model_relativeHlawka330Band0Box0660.signs := by
    simpa only [model_relativeHlawka330Band0Box0660,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0660.orders model_relativeHlawka330Band0Box0660.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0660.orders model_relativeHlawka330Band0Box0660.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0660.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0660_0_valid
    · exact cap_relativeHlawka330Band0Box0660_1_valid
    · exact cap_relativeHlawka330Band0Box0660_2_valid
    · exact cap_relativeHlawka330Band0Box0660_3_valid
    · exact cap_relativeHlawka330Band0Box0660_4_valid
    · exact cap_relativeHlawka330Band0Box0660_5_valid
    · exact cap_relativeHlawka330Band0Box0660_6_valid
    · exact cap_relativeHlawka330Band0Box0660_7_valid
  have hExtra : model_relativeHlawka330Band0Box0660.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0660.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0660,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0660.signs i (model_relativeHlawka330Band0Box0660.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0660 p (133/40 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridRelative67d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative67d20n128,support_relativeHlawka330Band0Box0660,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0660 valid_relativeHlawka330Band0Box0660
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(67/20 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0660 p ha hb X h he ht

#print axioms solution
