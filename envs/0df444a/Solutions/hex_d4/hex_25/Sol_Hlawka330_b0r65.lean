-- Prove2me | solution 1 for Hlawka330.b0r65
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:34:49.547269+00:00
-- url     : https://prove2.me/submissions/00e91379-751a-406b-9ca6-b6c6d7da3d52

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
private def cap_relativeHlawka330Band0Box0650_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0650_0_valid : cap_relativeHlawka330Band0Box0650_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0650_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0650_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0650_1_valid : cap_relativeHlawka330Band0Box0650_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0650_1) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0650_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(238821/100000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0650_2_valid : cap_relativeHlawka330Band0Box0650_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0650_2) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0650_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2488074228493/2500000000000:ℚ),(2147027/100000000:ℚ),(2147027/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0650_3_valid : cap_relativeHlawka330Band0Box0650_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0650_3) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0650_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(298231/25000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0650_4_valid : cap_relativeHlawka330Band0Box0650_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0650_4) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0650_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(119493/50000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0650_5_valid : cap_relativeHlawka330Band0Box0650_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0650_5) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0650_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0650_6_valid : cap_relativeHlawka330Band0Box0650_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0650_6) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0650_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(119493/50000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0650_7_valid : cap_relativeHlawka330Band0Box0650_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0650_7) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0650_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(298231/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0650_8_valid : cap_relativeHlawka330Band0Box0650_8.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0650_8) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0650 : ChartReplay 128 87 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative67d20n128 (by decide) (67/47:ℚ) 116901683476938084418459632428693196897969009293762157657746824472641834694783683093338510466225966994431804851856514783463394562505066397503944956201686303390180550324346270545695548204580286774659818537834389148301952154017937727179192503060064646227162005767430422864774060288559714478034926856636126431475815834224595229859754229097724991416219360311251546101957476643885126065748648387180409440830407762172565639442367964194954668541583559587249067940033430347212693092853754125392019541752151237228769265911562052930263237279638412096363777847487103228945723727313734687243567484049313433816238409960397503369912182196178426897804632520029972590347826183262296634201819548011215039331828237971971092915476464604657940189499627707859352922619145355391837373568279753581618212600556044432660911268702641881624697077504934868145379433049142732622848212176954407472692123535025306538070200887842763129672984431592354134535988396943312715536851871047069044130960066591027169441530845688738971234731252155318128487914902123433607093873957095789444749207756009136364024807510985403800615583622381070932092499110119257176018620438513020550419215113533800245803569063349808411683779253454137081649960139351659991031579353192955155636868629736692856940144051181094698409411513160404820229939075662987094604735473364651349187528028662330906762947273080025229658651660131093538117239101145002239339088548610467424621346019732570946237241378536148301187035748502183148346277204986192813988246985493319132347564915394604019543854868854002936843551439187161011138178775391160749556621590322198042957945197565777197601702960011486024373584004798901444697291809499139493455904325864597215344595273411153847191943266103998466087394046844731161180959118544325656721647637198363467184418807767300036161129148397919283805969411547963050926382134437336285662251145171494439241264676691850283766663959840223441346530191111503432375445473811285424126713202596830206035621433052222975102469394676471727878932095740302725688158280712027381238697943462578222765763078718948022917756253804529898262196169307648294602114354280569999806584712035613681067902941423243698136724462875741154364905309392293974141745135445415623649862977308151236841091815630661216503225771463225718 j.val
  caps := ![cap_relativeHlawka330Band0Box0650_0,cap_relativeHlawka330Band0Box0650_1,cap_relativeHlawka330Band0Box0650_2,cap_relativeHlawka330Band0Box0650_3,cap_relativeHlawka330Band0Box0650_4,cap_relativeHlawka330Band0Box0650_5,cap_relativeHlawka330Band0Box0650_6,cap_relativeHlawka330Band0Box0650_7,cap_relativeHlawka330Band0Box0650_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0650_0 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3682403157197066524749144853789176206993362939974714142480191877861270675524458048617168794800955939894095424217412213211525327888777474482297559862255548325060435140060963237412326250518463574475980640698803496896797379901645736440594219358425344 (-620497970404053916382589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_1 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3678630701984733432616648400891311136699706311620920630083784747977331962322673012883012838907025145923656766425630199402605897333504853560972260289145515900290864029980004562673328357264053410309666069914302441230000094894265574036797411493613825 (-30993114767950030419/7315000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_2 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3687595534826563484964162652249117581210933008929350911004865139263694106927350935586241667824664720713133664097049623361140078002883284719595173817574078511143765848131982880542347813502008680787789765368986377798824772347890208676124971802759425 (-310686453801907399804971/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_3 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3688310106341999580734330792585846403824536856056908465387345827000711716169613276563001824893401639099601734700864762475735765594462841762956166553381897314455922165709114427294373488004271251453841087888109017993872914643311584498312092960325762 (-310746649452670725962589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_4 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3683372493748315234017724332767495065823172608231290200784803861086236171653274215107094249195526882368365047679200970524505271085043839936440128532944770081383015224507010949177908002325741580757694152294878819288896784110179265935926487883649280 (-620661301364656747172589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_5 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3688178126540705305002135959571950849769094240988283021135325372499698639769344170035554842563129436818824220914780451073314500891579765419537850209528435985945427323225129585146235270106828589299454120808924393573498310468654322890228583762170112 (-310735529878017264075207/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_6 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3686836058401430847070712825585058074296809316976132762935716470961051523388057301694114781616099767543102081704292147468758178733297997999696861998819454143734393916087030512407173545943202518719765182908421944748127671149900782422302791073730821 (-621244915638137408672589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_7 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3685217449991712015491759624618505093678109610798859668814365150861788945653524061564120303294880622103966151810978086458046336574138541322123791817463273705199169696166803590873828702883514097653754381831013861319318204919222274596539190322860293 (-155243044607850420143691/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_8 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3687911119447144439692560883402986847827918556243610274420105927865515275584081039124733054346595348225459069353213644386515941457215668365185630771403527560383381428772224535526823759991222514964235343116954973592568447061981997526306408002425095 (-621426074462522485797021/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_9 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3687824018508615415633172898945656426597212797269022801590390022365952088069351975106593171371427024705745252730828803387879464649455308832062967574259259110410329550478137029970694723884371363773697662232803606683848996490678901486209376669417601 (-621411395947028635772589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_10 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3686538758726677781693188422021968468831991804240553570814307564376468310240729558044339720929999205411477822460999505179313551684414482378848365941102343392626031163845713238302072981739138163273831982766876023495605489167448305784764779585540360 (-310597419768599196492411/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_11 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3685744848258262695707815604553475870262322162085294058737416204016480719946985582969718458549193472424288712608095493912340643932806162152717304104748037007819948163155808115112939169005721964232597899909824072850839835411837849410117967046447368 (-310530525487097695832589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_12 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3688007440999382332583478349937193892233577599186990038116548843554965611899933384780360805864756783179916547849597381327956586835584251993638602987044665871749653496903848180792187878781417956879778118473423827129935252880051026010847993423663366 (-62144231110829717373/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0650_13 : ReplayLeaf 87 9 := (decodeReplayLeaf 16 3687987436956083208482615549923728166166672249678889528464923278776134232917791576827048293257040370034612083135370858831330942598305414171959324074540932775396163118033115512937723871160743377345170813511769027671296584437020222832622074695192835 (-77679867854255897209941/18287500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0650 : ChartTree 87 9 :=
  .split 2 true
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band0Box0650_0)
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0650_1)
          (.leaf leaf_relativeHlawka330Band0Box0650_2))
        (.leaf leaf_relativeHlawka330Band0Box0650_3)))
    (.split 1 false
      (.split 2 false
        (.leaf leaf_relativeHlawka330Band0Box0650_4)
        (.leaf leaf_relativeHlawka330Band0Box0650_5))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band0Box0650_6)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0650_7)
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0650_8)
              (.leaf leaf_relativeHlawka330Band0Box0650_9))))
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band0Box0650_10)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0650_11)
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0650_12)
              (.leaf leaf_relativeHlawka330Band0Box0650_13))))))

private def supportIndex_relativeHlawka330Band0Box0650 {n : ℕ} (start : ℕ) (h : start+n≤87)
    (j : Fin n) : Fin 87 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0650_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0650.support (supportIndex_relativeHlawka330Band0Box0650 0 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0650_through87 : ∀ j : Fin 23, ((model_relativeHlawka330Band0Box0650.support (supportIndex_relativeHlawka330Band0Box0650 64 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0650 : ∀ j, ((model_relativeHlawka330Band0Box0650.support j).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0650 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0650_through64 a
    rwa [hEq] at hValid
  by_cases ht87 : j.val<87
  · let a : Fin 23 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0650 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0650_through87 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0650_0_valid : leaf_relativeHlawka330Band0Box0650_0.Valid model_relativeHlawka330Band0Box0650 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0650_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_1_valid : leaf_relativeHlawka330Band0Box0650_1.Valid model_relativeHlawka330Band0Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0650_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_2_valid : leaf_relativeHlawka330Band0Box0650_2.Valid model_relativeHlawka330Band0Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0650_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_3_valid : leaf_relativeHlawka330Band0Box0650_3.Valid model_relativeHlawka330Band0Box0650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0650_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_4_valid : leaf_relativeHlawka330Band0Box0650_4.Valid model_relativeHlawka330Band0Box0650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0650_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_5_valid : leaf_relativeHlawka330Band0Box0650_5.Valid model_relativeHlawka330Band0Box0650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0650_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_6_valid : leaf_relativeHlawka330Band0Box0650_6.Valid model_relativeHlawka330Band0Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band0Box0650_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_7_valid : leaf_relativeHlawka330Band0Box0650_7.Valid model_relativeHlawka330Band0Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0650_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_8_valid : leaf_relativeHlawka330Band0Box0650_8.Valid model_relativeHlawka330Band0Box0650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0650_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_9_valid : leaf_relativeHlawka330Band0Box0650_9.Valid model_relativeHlawka330Band0Box0650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0650_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_10_valid : leaf_relativeHlawka330Band0Box0650_10.Valid model_relativeHlawka330Band0Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band0Box0650_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_11_valid : leaf_relativeHlawka330Band0Box0650_11.Valid model_relativeHlawka330Band0Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0650_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_12_valid : leaf_relativeHlawka330Band0Box0650_12.Valid model_relativeHlawka330Band0Box0650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0650_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0650_13_valid : leaf_relativeHlawka330Band0Box0650_13.Valid model_relativeHlawka330Band0Box0650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0650_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0650 : tree_relativeHlawka330Band0Box0650.Valid model_relativeHlawka330Band0Box0650 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band0Box0650_0_valid,⟨⟨leaf_relativeHlawka330Band0Box0650_1_valid,leaf_relativeHlawka330Band0Box0650_2_valid⟩,leaf_relativeHlawka330Band0Box0650_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0650_4_valid,leaf_relativeHlawka330Band0Box0650_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0650_6_valid,⟨leaf_relativeHlawka330Band0Box0650_7_valid,⟨leaf_relativeHlawka330Band0Box0650_8_valid,leaf_relativeHlawka330Band0Box0650_9_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0650_10_valid,⟨leaf_relativeHlawka330Band0Box0650_11_valid,⟨leaf_relativeHlawka330Band0Box0650_12_valid,leaf_relativeHlawka330Band0Box0650_13_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0650 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0650.orders model_relativeHlawka330Band0Box0650.signs := by
    simpa only [model_relativeHlawka330Band0Box0650,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0650.orders model_relativeHlawka330Band0Box0650.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0650.orders model_relativeHlawka330Band0Box0650.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0650.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0650_0_valid
    · exact cap_relativeHlawka330Band0Box0650_1_valid
    · exact cap_relativeHlawka330Band0Box0650_2_valid
    · exact cap_relativeHlawka330Band0Box0650_3_valid
    · exact cap_relativeHlawka330Band0Box0650_4_valid
    · exact cap_relativeHlawka330Band0Box0650_5_valid
    · exact cap_relativeHlawka330Band0Box0650_6_valid
    · exact cap_relativeHlawka330Band0Box0650_7_valid
    · exact cap_relativeHlawka330Band0Box0650_8_valid
  have hExtra : model_relativeHlawka330Band0Box0650.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0650.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0650,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0650.signs i (model_relativeHlawka330Band0Box0650.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0650 p (133/40 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridRelative67d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative67d20n128,support_relativeHlawka330Band0Box0650,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0650 valid_relativeHlawka330Band0Box0650
private def model_relativeHlawka330Band0Box0651 : ChartReplay 128 106 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative67d20n128 (by decide) (67/47:ℚ) 43743988316849786415918708416518913624884980939451088307303352649261679909291860145619207955459189050413404289598979759927473994694479427198470434416167374629766279077184207908068757674478595792658823216362327302118125945488986312993826429764927159885053247591351999440199860449170375389054787705922753824289057435089052487181575452006573282440714404315599003637808676692694546215189498234940660478750777752046673459679494555797168041089893231559608700902347625008669182226720585273828008441174823242589908053087063937598467575407550174181000526634210572936188312603988749735310240257968852521871849053374246815266269013056245969582664852000252956629432310687055098854240561732360457914865334830286435953452398783648750483287694700007932454166282104084513493246053060188194666646666768670727713279756770472542104285049619828216434420662668884408983912242989552769523123208117213249416118468824640422300558954704272953047053091367260312397242313683705243828686616612423079048285087036229809243864206571940050226616563586894595048830116792877737809308143874734527677456939170978618724161030606220662037946493386380053874281286142286418513319406044938704391574619502823779015209774906213697730840670146733517191614631735077327909248334221861947046896493244234455933289513378466175545548603021048725607966078619892657225505693906850604503172015800739060588566094197776867639209086361120514659472120400207977056753624066551360465070788368668293592470085738742522966992229364246766402299219292426993351195700205458194598933436330687394511552433609451635990290410714270381883037437387342497162322624893646788070765743159190419855376804731854801280959950593097138145987679042274719949299008183696789137355512494635725284018224313812922362484997816914215091194595198768334885353826391569869226715563260526547242179139388124587717696870432047750339956008554028530317705029595768126020794409272937416844166409639947336242648956517727303421136873129244924333651950310935407022819379786158111069582530188517744906265301626847345022466743956405289946538110987231742841486796110121915667637944009816920131746522469179139001564390613802494809735868375365295610178283998927060231297027293541520795613000956603940757520619293297334288643349981327914154882222598541003234607678503525883882744339031947358063890479075186617322283540370516789682982375180084490974730663023872803150325067416211177600863853768675041956382978385267028315435535982563368998900571383161335978905215620739258058169484820383882987079592931928307885046245181381456187549722341230871602844188010883335378456611325661271910544120626372876693008567985586641396890196341191237849416607424438101908913478232553507365893251705129393757957031158284130860128311768961409278070708764403135638670469 j.val
  caps := ![cap_relativeHlawka330Band0Box0650_7,cap_relativeHlawka330Band0Box0650_5,cap_relativeHlawka330Band0Box0650_2,cap_relativeHlawka330Band0Box0650_6,cap_relativeHlawka330Band0Box0650_1,cap_relativeHlawka330Band0Box0650_8,cap_relativeHlawka330Band0Box0650_4,cap_relativeHlawka330Band0Box0650_3]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0651_0 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3687802425602502431387021910282173346468329051454855782480434161601009419487243472276390521344587610036882634207247610779772889941711493496045275779751791439529952666431893275641254101775639626954629637389547781868283380970848828068188996366528643 (-62140776014892556659/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_1 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3687802034898531555331172241321891868259043816435163978942461771924172969944683964121978621155018592418287397088907979372623981469625459873688351425140336052676247319708663272254420442707389057801897445950056807101201332021124934641159247166124161 (-621407694192977954162589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_2 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3687661667985333020906925276248644029166466101185901706996727275643402644717058107753392675137224272039823285788746148644421759031766226388924287855993078720067568620151881443770985530105670175447638199400878035657888232163496595677799644497162371 (-155346010090628348845083/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_3 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3687661329375225092302361508571319567799442379728924467201050097644588784676198380499658583959989378683050397949270602253791190154665699946044664312429897143445152978522384373215068644801692625135601883865719659369072574109676336890231690666721409 (-31069198856447069349/7315000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_4 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3676336905019822518714538226973339599847543956851108617130620225700775533748544574398113410705754584588324028688692178905687842910923624811638221751519042986328366058364006146329683649847954476335758662281172851654523139323078729179882254473179265 (-15486894377128104369/3657500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_5 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3687583917895169119042392604097179303912724445414301266115128511570251837036922733552488457385076179188975771617305664008204008756288355920315266752947134030359992418743497582687642363621731306333167943252690317533766491535299539237786636563628163 (-621370936669962499382589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_6 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3687583605331991955523811618596870861852208086599531769296304713350225975994491851255819303712643030460526685330085810169533082913436983796934638887772885713521120290369953332473208709957478656102658672387899735313003238046094456666390508186411137 (-621370879750444676522589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_7 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3674840925563033729201235024055945656101140052257103042001688091398991277493930644791504410387006983853767979391436521068425231659010226931335440577305345692568008018474636378439276069937687962276147596246333567169458870068503366355210063550156929 (-12384474053873962653/2926000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_8 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3687824200837134903374693512072696250086286698998873689683389997881955589201839917110169368695294465063389650036656410690805809171217054423812101721141390972592301100934296850820654096694967194011936295973990744913470180652679108508823354505449600 (-621411430741898763482589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_9 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3687686959555701786917689250224292811544308851197439093176593021694357754956928329054238845092226875931953813481127054803871737955006043969373693454013706992530095377910935402424515359851634851644979567205901635802294959618071135653296887423053952 (-310694152131297300572589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_10 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3688146453472148700813771147944254678964526562952027670745955882795981743546680852207836156493011419576669734221440887461263589994338198508810696585745040479745350981056673259362749154551913263488224853480715795095333198814002012976394015129932039 (-621465721977680364372507/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_11 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3678931127291252195932886291575239933065159325306792839256074162894157041403337290235089433278195201353356535683822164035217474115240350503982747904848515402009191854886987858574431235475986870322896098542191381266059860647313840281379502738837767 (-619912921998744951482979/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_12 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3688227980367363349789788902685376781037758620550791871501213189732333325965631979626615074483037811290987409895024521723179527528387741653832542118549135705256981692066917935211127421489091448674459531438834639911739208727902544784964937441284359 (-621479469673115035267743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_13 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3679980948860459738495286224838880863582074909617669147776061031399466385908935000909205901830369542499060443490591378071280082758348765792090325327868618271922825410650991019364631713863613036620901177376801555939537964890578028794982446232965383 (-155022452604940289176191/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_14 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3684214799415230602005966919379043041246025878593095086959421603492861966868293340985065436018626085588789278532085728872274485568619240160771822836532609078200367169351524202872304762191806958821827381368162655476462287322603144325711480113795333 (-620803228795877618367411/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_15 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3687608375963732752944958708220183896818127072059920256922464599692079061399285331437830478338095181317743154324771607839167635262387426439706564566521447212672714980428175173871263388976154704267069942986946075014681832768334489822952001855541376 (-621375057382327638752589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_16 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3686637684972052653539248362474745611861598416639128087029347520632221083446311384880746734188074749614516161278290384066169819373282995338025691789635141238066619235819706139585617320614880794982138066588669947735548591767837247025184055514829063 (-62121149938776352101/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_17 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3686828973636096412423811561723826644768870577164500663364840617445979012416395678228616036058894142038243415307040687354738524109367312869979161300574820081422288493744148884633398752142778327356914039341921234792855996121472380406929531742654727 (-621243731009108194657743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_18 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3680255535611051821132588228240776695840555834765298386787453413030082184233363815563918970336227833546276957383883031128207136871969628579042622167765128220211802435161368309798866365114435256779244521852003845245069555542782472159793800589545735 (-24805443247513297214313/5852000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0651_19 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3683153308820764913703266628033835531623159995442363998928954168595234002096881221434417728546051609186846583995958865997081296802311124413517034210210155419663885650627944730576050644723931541497116460914255880837440657594268875643441635006812421 (-310312181884657859882589/73150000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0651 : ChartTree 106 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0651_0)
            (.leaf leaf_relativeHlawka330Band0Box0651_1))
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0651_2)
            (.leaf leaf_relativeHlawka330Band0Box0651_3)))
        (.leaf leaf_relativeHlawka330Band0Box0651_4))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0651_5)
          (.leaf leaf_relativeHlawka330Band0Box0651_6))
        (.leaf leaf_relativeHlawka330Band0Box0651_7)))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0651_8)
            (.leaf leaf_relativeHlawka330Band0Box0651_9))
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band0Box0651_10)
              (.leaf leaf_relativeHlawka330Band0Box0651_11))
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band0Box0651_12)
              (.leaf leaf_relativeHlawka330Band0Box0651_13))))
        (.leaf leaf_relativeHlawka330Band0Box0651_14))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0651_15)
          (.split 2 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band0Box0651_16)
              (.leaf leaf_relativeHlawka330Band0Box0651_17))
            (.leaf leaf_relativeHlawka330Band0Box0651_18)))
        (.leaf leaf_relativeHlawka330Band0Box0651_19)))

private def supportIndex_relativeHlawka330Band0Box0651 {n : ℕ} (start : ℕ) (h : start+n≤106)
    (j : Fin n) : Fin 106 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0651_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0651.support (supportIndex_relativeHlawka330Band0Box0651 0 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0651_through106 : ∀ j : Fin 42, ((model_relativeHlawka330Band0Box0651.support (supportIndex_relativeHlawka330Band0Box0651 64 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0651 : ∀ j, ((model_relativeHlawka330Band0Box0651.support j).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0651 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0651_through64 a
    rwa [hEq] at hValid
  by_cases ht106 : j.val<106
  · let a : Fin 42 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0651 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0651_through106 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0651_0_valid : leaf_relativeHlawka330Band0Box0651_0.Valid model_relativeHlawka330Band0Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0651_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_1_valid : leaf_relativeHlawka330Band0Box0651_1.Valid model_relativeHlawka330Band0Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0651_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_2_valid : leaf_relativeHlawka330Band0Box0651_2.Valid model_relativeHlawka330Band0Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0651_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_3_valid : leaf_relativeHlawka330Band0Box0651_3.Valid model_relativeHlawka330Band0Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0651_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_4_valid : leaf_relativeHlawka330Band0Box0651_4.Valid model_relativeHlawka330Band0Box0651 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0651_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_5_valid : leaf_relativeHlawka330Band0Box0651_5.Valid model_relativeHlawka330Band0Box0651 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0651_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_6_valid : leaf_relativeHlawka330Band0Box0651_6.Valid model_relativeHlawka330Band0Box0651 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0651_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_7_valid : leaf_relativeHlawka330Band0Box0651_7.Valid model_relativeHlawka330Band0Box0651 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0651_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_8_valid : leaf_relativeHlawka330Band0Box0651_8.Valid model_relativeHlawka330Band0Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0651_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_9_valid : leaf_relativeHlawka330Band0Box0651_9.Valid model_relativeHlawka330Band0Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0651_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_10_valid : leaf_relativeHlawka330Band0Box0651_10.Valid model_relativeHlawka330Band0Box0651 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0651_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_11_valid : leaf_relativeHlawka330Band0Box0651_11.Valid model_relativeHlawka330Band0Box0651 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0651_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_12_valid : leaf_relativeHlawka330Band0Box0651_12.Valid model_relativeHlawka330Band0Box0651 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0651_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_13_valid : leaf_relativeHlawka330Band0Box0651_13.Valid model_relativeHlawka330Band0Box0651 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0651_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_14_valid : leaf_relativeHlawka330Band0Box0651_14.Valid model_relativeHlawka330Band0Box0651 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0651_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_15_valid : leaf_relativeHlawka330Band0Box0651_15.Valid model_relativeHlawka330Band0Box0651 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0651_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_16_valid : leaf_relativeHlawka330Band0Box0651_16.Valid model_relativeHlawka330Band0Box0651 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0651_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_17_valid : leaf_relativeHlawka330Band0Box0651_17.Valid model_relativeHlawka330Band0Box0651 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0651_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_18_valid : leaf_relativeHlawka330Band0Box0651_18.Valid model_relativeHlawka330Band0Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0651_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0651_19_valid : leaf_relativeHlawka330Band0Box0651_19.Valid model_relativeHlawka330Band0Box0651 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0651_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0651 : tree_relativeHlawka330Band0Box0651.Valid model_relativeHlawka330Band0Box0651 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0651_0_valid,leaf_relativeHlawka330Band0Box0651_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0651_2_valid,leaf_relativeHlawka330Band0Box0651_3_valid⟩⟩,leaf_relativeHlawka330Band0Box0651_4_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0651_5_valid,leaf_relativeHlawka330Band0Box0651_6_valid⟩,leaf_relativeHlawka330Band0Box0651_7_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0651_8_valid,leaf_relativeHlawka330Band0Box0651_9_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0651_10_valid,leaf_relativeHlawka330Band0Box0651_11_valid⟩,⟨leaf_relativeHlawka330Band0Box0651_12_valid,leaf_relativeHlawka330Band0Box0651_13_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0651_14_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0651_15_valid,⟨⟨leaf_relativeHlawka330Band0Box0651_16_valid,leaf_relativeHlawka330Band0Box0651_17_valid⟩,leaf_relativeHlawka330Band0Box0651_18_valid⟩⟩,leaf_relativeHlawka330Band0Box0651_19_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0651 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0651.orders model_relativeHlawka330Band0Box0651.signs := by
    simpa only [model_relativeHlawka330Band0Box0651,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0651.orders model_relativeHlawka330Band0Box0651.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0651.orders model_relativeHlawka330Band0Box0651.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0651.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0650_7_valid
    · exact cap_relativeHlawka330Band0Box0650_5_valid
    · exact cap_relativeHlawka330Band0Box0650_2_valid
    · exact cap_relativeHlawka330Band0Box0650_6_valid
    · exact cap_relativeHlawka330Band0Box0650_1_valid
    · exact cap_relativeHlawka330Band0Box0650_8_valid
    · exact cap_relativeHlawka330Band0Box0650_4_valid
    · exact cap_relativeHlawka330Band0Box0650_3_valid
  have hExtra : model_relativeHlawka330Band0Box0651.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0651.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0651,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0651.signs i (model_relativeHlawka330Band0Box0651.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0651 p (133/40 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridRelative67d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative67d20n128,support_relativeHlawka330Band0Box0651,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0651 valid_relativeHlawka330Band0Box0651
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(67/20 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0650 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0651 p ha hb X h he ht

#print axioms solution
