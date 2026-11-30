-- Prove2me | solution 1 for Hlawka330.b1r62
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:49:42.596908+00:00
-- url     : https://prove2.me/submissions/b3106c9b-4a5c-40c4-99d8-29a2c994259b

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

def gridExponentsRelative271d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111028599918, 10111028599921), (10222418285679, 10222418285682), (10334167440449, 10334167440452),
  (10446274466941, 10446274466944), (10558737787035, 10558737787038), (10671555841398, 10671555841401), (10784727089129, 10784727089132),
  (10898250007401, 10898250007404), (11012123091123, 11012123091126), (11126344852597, 11126344852600), (11240913821199, 11240913821202),
  (11355828543061, 11355828543064), (11471087580757, 11471087580760), (11586689513006, 11586689513009), (11702632934377, 11702632934380),
  (11818916455000, 11818916455003), (11935538700291, 11935538700294), (12052498310677, 12052498310680), (12169793941329, 12169793941332),
  (12287424261904, 12287424261907), (12405387956294, 12405387956297), (12523683722377, 12523683722380), (12642310271773, 12642310271776),
  (12761266329617, 12761266329620), (12880550634320, 12880550634323), (13000161937351, 13000161937354), (13120099003014, 13120099003017),
  (13240360608238, 13240360608241), (13360945542363, 13360945542366), (13481852606939, 13481852606942), (13603080615528, 13603080615531),
  (13724628393501, 13724628393504), (13846494777857, 13846494777860), (13968678617029, 13968678617032), (14091178770706, 14091178770709),
  (14213994109652, 14213994109655), (14337123515531, 14337123515534), (14460565880741, 14460565880744), (14584320108239, 14584320108242),
  (14708385111387, 14708385111390), (14832759813782, 14832759813785), (14957443149108, 14957443149111), (15082434060977, 15082434060980),
  (15207731502783, 15207731502786), (15333334437552, 15333334437555), (15459241837798, 15459241837801), (15585452685385, 15585452685388),
  (15711965971387, 15711965971390), (15838780695952, 15838780695955), (15965895868171, 15965895868174), (16093310505949, 16093310505952),
  (16221023635873, 16221023635876), (16349034293095, 16349034293098), (16477341521202, 16477341521205), (16605944372101, 16605944372104),
  (16734841905901, 16734841905904), (16864033190795, 16864033190798), (16993517302951, 16993517302954), (17123293326398, 17123293326401),
  (17253360352920, 17253360352923), (17383717481947, 17383717481950), (17514363820452, 17514363820455), (17645298482847, 17645298482850),
  (17776520590885, 17776520590888), (17908029273558, 17908029273561), (18039823667003, 18039823667006), (18171902914404, 18171902914407),
  (18304266165900, 18304266165903), (18436912578495, 18436912578498), (18569841315965, 18569841315968), (18703051548771, 18703051548774),
  (18836542453972, 18836542453975), (18970313215141, 18970313215144), (19104363022279, 19104363022282), (19238691071734, 19238691071737),
  (19373296566121, 19373296566124), (19508178714241, 19508178714244), (19643336731003, 19643336731006), (19778769837350, 19778769837353),
  (19914477260181, 19914477260184), (20050458232277, 20050458232280), (20186711992231, 20186711992234), (20323237784373, 20323237784376),
  (20460034858703, 20460034858706), (20597102470817, 20597102470820), (20734439881847, 20734439881850), (20872046358387, 20872046358390),
  (21009921172429, 21009921172432), (21148063601301, 21148063601304), (21286472927602, 21286472927605), (21425148439139, 21425148439142),
  (21564089428864, 21564089428867), (21703295194819, 21703295194822), (21842765040071, 21842765040074), (21982498272654, 21982498272657),
  (22122494205517, 22122494205520), (22262752156459, 22262752156462), (22403271448081, 22403271448084), (22544051407724, 22544051407727),
  (22685091367424, 22685091367427), (22826390663848, 22826390663851), (22967948638251, 22967948638254), (23109764636419, 23109764636422),
  (23251838008620, 23251838008623), (23394168109556, 23394168109559), (23536754298311, 23536754298314), (23679595938302, 23679595938305),
  (23822692397236, 23822692397239), (23966043047057, 23966043047060), (24109647263905, 24109647263908), (24253504428067, 24253504428070),
  (24397613923935, 24397613923938), (24541975139959, 24541975139962), (24686587468604, 24686587468607), (24831450306311, 24831450306314),
  (24976563053448, 24976563053451), (25121925114274, 25121925114277), (25267535896897, 25267535896900), (25413394813231, 25413394813234),
  (25559501278957, 25559501278960), (25705854713487, 25705854713490), (25852454539921, 25852454539924), (25999300185012, 25999300185015),
  (26146391079126, 26146391079129), (26293726656208, 26293726656211), (26441306353741, 26441306353744), (26589129612714, 26589129612717),
  (26737195877585, 26737195877588)
]

def supportGridRelative271d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative271d80n128[i.val]!⟩

theorem supportGridValidRelative271d80n128 : supportGridRelative271d80n128.Valid (271/191:ℚ) (271/191:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (541/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2275217724087/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1563885530377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12275217724087/10000000000000 : ℝ) ^ (541/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12275217724087/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(541/160:ℚ)) ⟨12275217724087, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (216235988351/156250000000 : ℝ) ^ (541/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(216235988351/156250000000:ℚ)) (y:=(3:ℚ)) (p:=(541/160:ℚ)) ⟨216235988351, 156250000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (541/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(278303423/226543750:ℚ),(9809701431/4530875000:ℚ),(720403/1000000:ℚ),(2275217724087/10000000000000:ℚ),(1563885530377/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0620_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000447/2000000000000:ℚ),(20071/50000000:ℚ),(52269/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_0_valid : cap_relativeHlawka330Band1Box0620_0.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_0) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(424169379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(424169379/5000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000447/2000000000000:ℚ),(52269/25000000:ℚ),(52269/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_1_valid : cap_relativeHlawka330Band1Box0620_1.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_1) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999577665447/2000000000000:ℚ),(37801/10000000:ℚ),(26133/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_2_valid : cap_relativeHlawka330Band1Box0620_2.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_2) (p:=(541/160:ℚ)) (caps:=![⟨(424169379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(424169379/5000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999577665447/2000000000000:ℚ),(37801/10000000:ℚ),(2007/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_3_valid : cap_relativeHlawka330Band1Box0620_3.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_3) (p:=(541/160:ℚ)) (caps:=![⟨(424169379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(424169379/5000000000000:ℚ),(424169379/5000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(424169379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(312368028439/312500000000:ℚ),(94497/25000000:ℚ),(94497/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_4_valid : cap_relativeHlawka330Band1Box0620_4.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_4) (p:=(541/160:ℚ)) (caps:=![⟨(424169379/5000000000000:ℚ),(424169379/5000000000000:ℚ)⟩,⟨(424169379/5000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(424169379/5000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(104473/50000000:ℚ),(981547/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_5_valid : cap_relativeHlawka330Band1Box0620_5.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_5) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(156250000073/156250000000:ℚ),(52269/25000000:ℚ),(217217/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_6_valid : cap_relativeHlawka330Band1Box0620_6.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_6) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(981547/50000000:ℚ),(1085413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_7_valid : cap_relativeHlawka330Band1Box0620_7.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_7) (p:=(541/160:ℚ)) (caps:=![⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(156250000073/156250000000:ℚ),(217217/20000000:ℚ),(217217/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_8_valid : cap_relativeHlawka330Band1Box0620_8.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_8) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(981547/50000000:ℚ),(104473/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_9_valid : cap_relativeHlawka330Band1Box0620_9.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_9) (p:=(541/160:ℚ)) (caps:=![⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(156250000073/156250000000:ℚ),(217217/20000000:ℚ),(52269/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_10_valid : cap_relativeHlawka330Band1Box0620_10.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_10) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0620_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(1085413/100000000:ℚ),(981547/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0620_11_valid : cap_relativeHlawka330Band1Box0620_11.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0620_11) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0620 : ChartReplay 128 68 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n128 (by decide) (271/191:ℚ) 149746979066418996707965157795298476472323221381868100160316255418109372546404417163938924233890195709663558199701270815845804726982560782512154117956516143216661021925975998047491699973712527359395675406641595533071781987670999556283950671560338398309166269336107968746558278866377544543068857510616683454806269006264024493525255131273968775362376762336620455188577234354050015419489569733368326519752628186688806902681167681921644740723782900747427841961283101177797751480435453198234515055074894339144189666291715280032792983208464563873002653145935378539275751643918073068981944423998206533421648578538776304047900857088559547084358019680239477758616484424768240618221175308142302196576934917832855793874208043215150984738141093563172175173338838313129157100985135078140750684638389577136797848448304219417822690141868672607201203644949422966025798055417852638233747741366939327562741197195148936730004842920742751039698855193761438730873511656893113722962943677386293619529783685470829045115654003719746613066331964758563777657535985813833732408730427019513056758721542280758418170836442882702304902221165579783753929192523762025950363358340353686240020583900556971720657270702095087832190397842015056960727960136230890895894156740304031817090099762681447114269461088851526384265174454440329116514807292678120152603075678815737626206236057616985946266380175483760471064229034407013746395137784312808472249531166507459439909918590613814741402692506668454081751310072108526566038466183391917529948880732120429048777686113984440178917631906956649645780754443723469609743745707079344935271459012573752446247129555620227344769444665961933607811111096684985161370122091125369802443053408529847550363270814523064929356154064301784928731127106482255456410025487104 j.val
  caps := ![cap_relativeHlawka330Band1Box0620_0,cap_relativeHlawka330Band1Box0620_1,cap_relativeHlawka330Band1Box0620_2,cap_relativeHlawka330Band1Box0620_3,cap_relativeHlawka330Band1Box0620_4,cap_relativeHlawka330Band1Box0620_5,cap_relativeHlawka330Band1Box0620_6,cap_relativeHlawka330Band1Box0620_7,cap_relativeHlawka330Band1Box0620_8,cap_relativeHlawka330Band1Box0620_9,cap_relativeHlawka330Band1Box0620_10,cap_relativeHlawka330Band1Box0620_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0620_0 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3794830829452382191051476523397317771741015288073265556813916751746581014989739771591925472348911907738092630317740593136302363884368400975551570077825843434123211497812524786140778728954656866858553255384216846266294078137315207471152005023785089 (-792134997611606871470079/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_1 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3794878417196011371914231868622336819141931761747608767715577644409101240682695517303876979534825888562501873195031482297321710817596527967045435640454633043640196789238809810398487059871345658470861260794249983350527489086541084404260024767168770 (-792144924654869087479737/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_2 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3794854167502897276805689792702797118318168679955437865684990920293162498664122190852094220959475977210489554952238898881190103881261132418062798284744271216619618383208296153208879777080069606499693078115738720278356207561512934766032675008626946 (-792139859638241080742079/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_3 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3794553507773995947656323221654614607767850495955503792089226601194506436803202530984036758462707474916154655096494220993278687775447724322817170193925833275927637504057030215916080983444911719977383538211734436207590154749933158652509446256062595 (-792077101662763258846737/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_4 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3794859168513722198525143970155372764944449596730486358323898275729267410980611445132007910439519009678824675717887854775190310724618862162245063710116265918246963723990265750101047276197174743287589724028001224521965986276528783781900345096225028 (-3960704525200172240906031/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_5 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3791366170828148127194359805330009191890545705812031502179416034648550795266451601609355663082644445781820263687177978926429879220598278287519313743636046997680552948882869411768009599702471945775125846363575240726797947796057458447695472560914689 (-79141177678141874039191311/18123500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_6 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3788855012220884739963439966326257804452743692920015547981337206686289339752576336353335764339671136560881047036698869133702554051721547929548903236583777166715301960218597738817947319737168414326348304675231690128424813825265978071483071688032513 (-988609504016979530475327/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_7 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3793776449670183684495826946526312328903596605175781083317482567170336110995005056281356707990431576166214965428153061377820463720599203677309124253028191694121708342270833428875983453788106261829430870695187456484606974720184611584966082046193794 (-989893625327060098964553/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_8 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3793367044002777107793668989548621656672239094500674548726355969002730444009986913521574823926145444965961607484922050531018789678586998714279966963591238997524979697889488186977870676713947694066364327734084723811725002051527223741517835466391814 (-989786791544647558834851/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_9 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3794457029940170466270489638097836508484975623641086131800643790100202311669590847305625449428655469719859810341379338433756066709337718468668947452648870077793475579483755957356536574011081104574412536178937300567969147870205266346556965482873094 (-316822787361192352947/72494000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_10 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3794564734001420841347359295173071530079035457828294625740761756849427999102061044379587608702219059347689052563591158690490906837793315556250090916682682022863380244492251966523589889323688498474771537327530075734940167061951929288738535314325632 (-3960397215078878598667299/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_11 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3789636654584620257039534863618007340272047381471797211022557641460112036809968923509782035332309894216184862637920745388053249652484595873444701950084099458116758453788452882439798852460737930810858346783578478024492441862189229037054812581077120 (-3955253745005800504654203/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_12 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3790711168644774676928727323181742883003669907761341914043284656549802902302555032227158951316381705890229303114943120819284742848368687510551077408719976169746045532243440219625024936848453565709130138865389585914153805714662143883825853233610880 (-989093807348015987816577/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_13 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3792211159328996355197063047767846857388870969526318984264867643134403923686056069619211615667225207150297788600517177032609417482095022534158630416066396535840070070624977304329210647789640977808807695313274708705547652162406747233990558401413248 (-989485195815009768265803/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0620_14 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3790540066352549710948790442412730849993757382983184592193748176472050127535812659699648006372857998418890345287830243867486095941315700920714780216749321534858819467663528763283429042465016556076532837148940400252423992207061578355400855206670464 (-61815572883658409330997/14158984375000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0620 : ChartTree 68 12 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band1Box0620_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0620_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0620_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0620_3)
                      (.leaf leaf_relativeHlawka330Band1Box0620_4)))))
              (.leaf leaf_relativeHlawka330Band1Box0620_5))
            (.leaf leaf_relativeHlawka330Band1Box0620_6))
          (.leaf leaf_relativeHlawka330Band1Box0620_7))
        (.leaf leaf_relativeHlawka330Band1Box0620_8))
      (.leaf leaf_relativeHlawka330Band1Box0620_9))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0620_10)
            (.leaf leaf_relativeHlawka330Band1Box0620_11))
          (.leaf leaf_relativeHlawka330Band1Box0620_12))
        (.leaf leaf_relativeHlawka330Band1Box0620_13))
      (.leaf leaf_relativeHlawka330Band1Box0620_14))

private def supportIndex_relativeHlawka330Band1Box0620 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0620_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0620.support (supportIndex_relativeHlawka330Band1Box0620 0 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0620_through68 : ∀ j : Fin 4, ((model_relativeHlawka330Band1Box0620.support (supportIndex_relativeHlawka330Band1Box0620 64 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0620 : ∀ j, ((model_relativeHlawka330Band1Box0620.support j).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0620 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0620_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0620 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0620_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0620_0_valid : leaf_relativeHlawka330Band1Box0620_0.Valid model_relativeHlawka330Band1Box0620 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0620_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_1_valid : leaf_relativeHlawka330Band1Box0620_1.Valid model_relativeHlawka330Band1Box0620 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0620_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_2_valid : leaf_relativeHlawka330Band1Box0620_2.Valid model_relativeHlawka330Band1Box0620 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0620_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_3_valid : leaf_relativeHlawka330Band1Box0620_3.Valid model_relativeHlawka330Band1Box0620 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0620_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_4_valid : leaf_relativeHlawka330Band1Box0620_4.Valid model_relativeHlawka330Band1Box0620 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0620_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_5_valid : leaf_relativeHlawka330Band1Box0620_5.Valid model_relativeHlawka330Band1Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0620_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_6_valid : leaf_relativeHlawka330Band1Box0620_6.Valid model_relativeHlawka330Band1Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0620_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_7_valid : leaf_relativeHlawka330Band1Box0620_7.Valid model_relativeHlawka330Band1Box0620 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0620_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_8_valid : leaf_relativeHlawka330Band1Box0620_8.Valid model_relativeHlawka330Band1Box0620 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0620_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_9_valid : leaf_relativeHlawka330Band1Box0620_9.Valid model_relativeHlawka330Band1Box0620 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0620_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_10_valid : leaf_relativeHlawka330Band1Box0620_10.Valid model_relativeHlawka330Band1Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0620_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_11_valid : leaf_relativeHlawka330Band1Box0620_11.Valid model_relativeHlawka330Band1Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0620_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_12_valid : leaf_relativeHlawka330Band1Box0620_12.Valid model_relativeHlawka330Band1Box0620 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0620_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_13_valid : leaf_relativeHlawka330Band1Box0620_13.Valid model_relativeHlawka330Band1Box0620 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0620_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0620_14_valid : leaf_relativeHlawka330Band1Box0620_14.Valid model_relativeHlawka330Band1Box0620 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0620) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band1Box0620_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0620 : tree_relativeHlawka330Band1Box0620.Valid model_relativeHlawka330Band1Box0620 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0620_0_valid,⟨leaf_relativeHlawka330Band1Box0620_1_valid,⟨leaf_relativeHlawka330Band1Box0620_2_valid,⟨leaf_relativeHlawka330Band1Box0620_3_valid,leaf_relativeHlawka330Band1Box0620_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0620_5_valid⟩,leaf_relativeHlawka330Band1Box0620_6_valid⟩,leaf_relativeHlawka330Band1Box0620_7_valid⟩,leaf_relativeHlawka330Band1Box0620_8_valid⟩,leaf_relativeHlawka330Band1Box0620_9_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0620_10_valid,leaf_relativeHlawka330Band1Box0620_11_valid⟩,leaf_relativeHlawka330Band1Box0620_12_valid⟩,leaf_relativeHlawka330Band1Box0620_13_valid⟩,leaf_relativeHlawka330Band1Box0620_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0620 (p : ℝ) (hpa : (541/160 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (278303423/226543750 : ℝ) (9809701431/4530875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0620.orders model_relativeHlawka330Band1Box0620.signs := by
    simpa only [model_relativeHlawka330Band1Box0620,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0620.orders model_relativeHlawka330Band1Box0620.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0620.orders model_relativeHlawka330Band1Box0620.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0620.caps j).Valid (541/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0620_0_valid
    · exact cap_relativeHlawka330Band1Box0620_1_valid
    · exact cap_relativeHlawka330Band1Box0620_2_valid
    · exact cap_relativeHlawka330Band1Box0620_3_valid
    · exact cap_relativeHlawka330Band1Box0620_4_valid
    · exact cap_relativeHlawka330Band1Box0620_5_valid
    · exact cap_relativeHlawka330Band1Box0620_6_valid
    · exact cap_relativeHlawka330Band1Box0620_7_valid
    · exact cap_relativeHlawka330Band1Box0620_8_valid
    · exact cap_relativeHlawka330Band1Box0620_9_valid
    · exact cap_relativeHlawka330Band1Box0620_10_valid
    · exact cap_relativeHlawka330Band1Box0620_11_valid
  have hExtra : model_relativeHlawka330Band1Box0620.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0620.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0620,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0620.signs i (model_relativeHlawka330Band1Box0620.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0620 p (541/160 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n128,support_relativeHlawka330Band1Box0620,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0620 valid_relativeHlawka330Band1Box0620
private def cap_relativeHlawka330Band1Box0621_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4978089153249/5000000000000:ℚ),(1961879/100000000:ℚ),(1961879/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0621_6_valid : cap_relativeHlawka330Band1Box0621_6.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0621_6) (p:=(541/160:ℚ)) (caps:=![⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0621 : ChartReplay 128 136 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n128 (by decide) (271/191:ℚ) 19769970803133335182393488396750567168397036074140576357113960213145549448222207989335072669915944453852649689510738235151907144546865872604903836232164811496032802275114301953975469201787146290055661470804964743909534428206699704899865653746878331466127084136718247589699167994008894991067315491590976066946674883268716618264704449102116156420475528427857655309962382261047246480310079559811460980374049075532642890456233487653126615314601796520867238444531357951411885986863237666463861264509915347904719487775966712706214172332216693270047199176682178126312615419242028402540849080405942604139397926882032889199579187862688860434696459058037618836031692737358159220576155178191958372627124028640859486775477418355752766384492723451451408781726621385978009256779096673017647741838870177038498452704854093341573406809621882870870626082758342803044619463183529161612427290127118317083552658114310997184398832775292831614741031840793195293516387539010672408051438925669680365783527621198972573672802455726518372651662978384998445362575430895826168350612245152941116756079520080212722534815851636237947751428725161055077368949635596259453456840157313268353318164962094836136287528507060522409196456050455405382480891779787926334598163646258294399701657544149462971006532329901074810400088338447881645318764350716679347457397089375271458364689542724233562710021166411712689328298774910068472077913884917601869885319781583086252068481510419496036274140428559272020388219429784194140230005552106194424765422509747772129038198159790488883016533763613857775805839975090083078706018881446596066050219051006569661987199153306177822901680795250465633587786252795271038846531565974512766978183011391715266559854375895136261457218691749164227041805371532594393242384450562494412270469891024712183278971898278527634103576280946036421354502150357183150614860658656773915162419403467735506416203241763885157706765839064135037792855016863172419959375087340531731780300269949757721712487988196583505958631764250951158035389303216959029298763169556495065429020743086322219598997369127820993187638562570224439237620706900854800898716670660030613259711774214106172579582599382170138954178547793713321940765175744976206485407630552004902985858379079214836472673580551916281906566075319319996415959431583341133717277783236645043838697128203435383069740018376865425065855957000145804534827669865250678314547291207447886173777844529149845089897872676585558487862283641731243552721362963765655895026397348234147575025123394781625239959785440630269265568759245567552580103677543745325753518282175230862873096674999101598021443993432245116051565545073973779309466706448990843345543799583585743770272954799700071613250042557190021839113750481855416007457098403033127116393548009742562014390267672130643212723654361800290963379515848685169512240065083396532639607048835744908710806004115966507066991696091133270459585378231359662890580869234698485598684173822347510959298626610419333918641645943117631005387550929010470819952299525889469749034523712177523600780323870812760600429038409572497489960064117964116979734317864565833966796236026712860375875927526812649062828845734539462557949267581991010230714779017485745238521229036773526817940116498994624636078038297790930593319036156551668085887812395025358049387892456731853561612048755447602173659997735083199109468660249811231962703184874199549073240417185289649715590129820176342568097311162259178185633148083240586236915106383137837162170639189864750268739620505744466631348449991085414349777040 j.val
  caps := ![cap_relativeHlawka330Band1Box0620_6,cap_relativeHlawka330Band1Box0620_1,cap_relativeHlawka330Band1Box0620_9,cap_relativeHlawka330Band1Box0620_10,cap_relativeHlawka330Band1Box0620_11,cap_relativeHlawka330Band1Box0620_8,cap_relativeHlawka330Band1Box0621_6,cap_relativeHlawka330Band1Box0620_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0621_0 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3794498418514130685712424060779926403753866904901862626087253297717711395774251757611382351745215217966860325904802634616854633632356532369118576912873327773104474632430549262083292111496805472072062506106025841216794603664521804469945825393209473 (-1980164000321809892371347/453087500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_1 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3794450101456423523427557343139659002544940689370854335876042895508093436315575924063689561821205631081939684854504353574311239591198003558200891973564651798084517370807093917440524377597888844416899083633006398044558204176021977016667559126544513 (-3960277529925166280234799/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_2 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3794772171762917992452158212597533308408798331770816806408024094670624078743764234614336796756085226155947360332181504374595475968402620088494444310282301087987530891156891669237935085508724753462519028094123072424068304059801221068271898521534593 (-3960613684889251564661703/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_3 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3794625084741423866928183760626741260829534371254607133139053546032099939280617884932033123572375212945298621738209365807126213474894598907129346847644181285826415258447339983316443089428402698224364624575622129282733285562966244565078447194968193 (-495057534528265800868839/113271875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_4 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3782455723979036110522050912648347621753111031895468920283605047909004872634529165347129247466554013440907487872272701610525342628321348960186549480337855802873702122850126252955268010398256838017470360457921980305760138390401056866270962733351041 (-7710466867847041987101/1769873046875000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_5 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3794862684849458199523762103491870937968186643089790758239914034288013239058152419549917952176789232195902610835664990767112590278687862051744373065274598662255155389284883489882137882916422184867621374599424179429783528167071323318107862460756097 (-247544261740473068995863/56635937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_6 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3793865608316291496133376996449694304249875931070395041075654386325001160722605293745220176699745634244462389503773411583756231094405788485046377013791949722233979774179435574402731578547280836981380141373131984122701395830418573138539164206317826 (-1979833825805469066128847/453087500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_7 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3793498607053170060472814660455434900059950007282979682387949629117487232708386017929425809730978330944668061948873431095000318935630127670226974268806893281336052391771850252454712296638930084598792223937813718814925944683663357511920862295703810 (-3959284523111603262074799/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_8 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3794466302647741391369839452958278774916618800968923862323072674121081030593425126270602294658818433085428672962112127277975805761659011912609013916498868989653001470097403945048361971923900253078308397188472663682505990249870619404361643817386242 (-3960294413199199821809799/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_9 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3794123525030800693465413922807737128462767045254441100164803128476024568518604826346362298651876694615146773752308027666023054964439614061468578668221854234724993764310090797606892437501192507113529159109156404863762761247552421480100439495229698 (-989984210098120971877053/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_10 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3793426873804153693628940213839877137534191975769232185306741748149618211455680034961185631846305178007175059368009896346224538258229658155862573951575512700925067906140521089694766506237536541682674032998827584514711981557759875819184766165258370 (-123725300563064974096143/28317968750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_11 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3793414188948572086628247845899960848123635679166794117322961995115396408872979123218370908596218831692521863342345495552915663281298752826210360083456771913411209286544501712557645217148951318237455933884657261387253229845090630349817869619118342 (-791839280241404536704117/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_12 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3793919629651970557687487716464108588784654820920489197297258483250981368793124359187956203486634725994360942764163551456661888199639448211979971694231952058339791106837862260056885868855427498730880844566927082630190645130429997411996388207022210 (-395972385518804071995519/90617500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_13 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3793935518280111259748891062825167551359796189307411649670599334384980628580521252490053298680856527000151991919492121324760249719274873545529243122654823541847618190295491048966654626810146862192778029204516578897707827436797926333688615630225670 (-1979870253879188405723547/453087500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_14 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3791432225846124118535543349681614909560963701000745311581925127473753025998026965174135393499830357111886043582114653424888128264445218857270088086718590591100961449109580374612817415789050287884053057918499151086255507096059564231203864007885063 (-989281950644091423888303/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_15 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3794033558929820281333400036980170988420169310227668668155000557170562578164410385741843933943820969880018365846189671824631963890288445771102497497604246109148032825968389142596743507934694400037289354393890128767377323804635217300627680895648002 (-989960750771930446623303/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_16 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3793871520969714686843183980649120454109303802096540432261291213859555604007716529682117773381388682920422444249453680450572776431262631848140019773441602967349742154032871033624706788019787464034663630476492185438533195852452899785285014847176966 (-1979836852553869743181047/453087500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0621_17 : ReplayLeaf 136 8 := (decodeReplayLeaf 16 3789076411137600957022773460795962743864942511613553123282075748146222503949129238517650489844216592436175802511866969896439794628447265606825149239638656240235466611801263625046425138575730823455251376109375809105486240354018436207605390874198279 (-988667249209085957579553/226543750000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0621 : ChartTree 136 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0621_0)
            (.leaf leaf_relativeHlawka330Band1Box0621_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0621_2)
            (.leaf leaf_relativeHlawka330Band1Box0621_3)))
        (.leaf leaf_relativeHlawka330Band1Box0621_4))
      (.leaf leaf_relativeHlawka330Band1Box0621_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0621_6)
              (.leaf leaf_relativeHlawka330Band1Box0621_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0621_8)
              (.leaf leaf_relativeHlawka330Band1Box0621_9)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0621_10)
              (.leaf leaf_relativeHlawka330Band1Box0621_11))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0621_12)
              (.leaf leaf_relativeHlawka330Band1Box0621_13))))
        (.leaf leaf_relativeHlawka330Band1Box0621_14))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0621_15)
          (.leaf leaf_relativeHlawka330Band1Box0621_16))
        (.leaf leaf_relativeHlawka330Band1Box0621_17)))

private def supportIndex_relativeHlawka330Band1Box0621 {n : ℕ} (start : ℕ) (h : start+n≤136)
    (j : Fin n) : Fin 136 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0621_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0621.support (supportIndex_relativeHlawka330Band1Box0621 0 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0621_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0621.support (supportIndex_relativeHlawka330Band1Box0621 64 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0621_through136 : ∀ j : Fin 8, ((model_relativeHlawka330Band1Box0621.support (supportIndex_relativeHlawka330Band1Box0621 128 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0621 : ∀ j, ((model_relativeHlawka330Band1Box0621.support j).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0621 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0621_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0621 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0621_through128 a
    rwa [hEq] at hValid
  by_cases ht136 : j.val<136
  · let a : Fin 8 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0621 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0621_through136 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0621_0_valid : leaf_relativeHlawka330Band1Box0621_0.Valid model_relativeHlawka330Band1Box0621 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0621_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_1_valid : leaf_relativeHlawka330Band1Box0621_1.Valid model_relativeHlawka330Band1Box0621 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0621_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_2_valid : leaf_relativeHlawka330Band1Box0621_2.Valid model_relativeHlawka330Band1Box0621 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0621_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_3_valid : leaf_relativeHlawka330Band1Box0621_3.Valid model_relativeHlawka330Band1Box0621 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0621_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_4_valid : leaf_relativeHlawka330Band1Box0621_4.Valid model_relativeHlawka330Band1Box0621 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0621_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_5_valid : leaf_relativeHlawka330Band1Box0621_5.Valid model_relativeHlawka330Band1Box0621 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0621_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_6_valid : leaf_relativeHlawka330Band1Box0621_6.Valid model_relativeHlawka330Band1Box0621 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0621_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_7_valid : leaf_relativeHlawka330Band1Box0621_7.Valid model_relativeHlawka330Band1Box0621 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0621_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_8_valid : leaf_relativeHlawka330Band1Box0621_8.Valid model_relativeHlawka330Band1Box0621 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0621_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_9_valid : leaf_relativeHlawka330Band1Box0621_9.Valid model_relativeHlawka330Band1Box0621 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0621_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_10_valid : leaf_relativeHlawka330Band1Box0621_10.Valid model_relativeHlawka330Band1Box0621 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0621_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_11_valid : leaf_relativeHlawka330Band1Box0621_11.Valid model_relativeHlawka330Band1Box0621 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0621_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_12_valid : leaf_relativeHlawka330Band1Box0621_12.Valid model_relativeHlawka330Band1Box0621 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0621_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_13_valid : leaf_relativeHlawka330Band1Box0621_13.Valid model_relativeHlawka330Band1Box0621 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0621_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_14_valid : leaf_relativeHlawka330Band1Box0621_14.Valid model_relativeHlawka330Band1Box0621 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0621_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_15_valid : leaf_relativeHlawka330Band1Box0621_15.Valid model_relativeHlawka330Band1Box0621 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0621_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_16_valid : leaf_relativeHlawka330Band1Box0621_16.Valid model_relativeHlawka330Band1Box0621 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0621_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0621_17_valid : leaf_relativeHlawka330Band1Box0621_17.Valid model_relativeHlawka330Band1Box0621 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0621) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0621_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0621 : tree_relativeHlawka330Band1Box0621.Valid model_relativeHlawka330Band1Box0621 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0621_0_valid,leaf_relativeHlawka330Band1Box0621_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0621_2_valid,leaf_relativeHlawka330Band1Box0621_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0621_4_valid⟩,leaf_relativeHlawka330Band1Box0621_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0621_6_valid,leaf_relativeHlawka330Band1Box0621_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0621_8_valid,leaf_relativeHlawka330Band1Box0621_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0621_10_valid,leaf_relativeHlawka330Band1Box0621_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0621_12_valid,leaf_relativeHlawka330Band1Box0621_13_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0621_14_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0621_15_valid,leaf_relativeHlawka330Band1Box0621_16_valid⟩,leaf_relativeHlawka330Band1Box0621_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0621 (p : ℝ) (hpa : (541/160 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (278303423/226543750 : ℝ) (9809701431/4530875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0621.orders model_relativeHlawka330Band1Box0621.signs := by
    simpa only [model_relativeHlawka330Band1Box0621,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0621.orders model_relativeHlawka330Band1Box0621.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0621.orders model_relativeHlawka330Band1Box0621.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0621.caps j).Valid (541/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0620_6_valid
    · exact cap_relativeHlawka330Band1Box0620_1_valid
    · exact cap_relativeHlawka330Band1Box0620_9_valid
    · exact cap_relativeHlawka330Band1Box0620_10_valid
    · exact cap_relativeHlawka330Band1Box0620_11_valid
    · exact cap_relativeHlawka330Band1Box0620_8_valid
    · exact cap_relativeHlawka330Band1Box0621_6_valid
    · exact cap_relativeHlawka330Band1Box0620_7_valid
  have hExtra : model_relativeHlawka330Band1Box0621.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0621.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0621,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0621.signs i (model_relativeHlawka330Band1Box0621.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0621 p (541/160 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n128,support_relativeHlawka330Band1Box0621,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0621 valid_relativeHlawka330Band1Box0621
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (541/160 : ℝ)≤p) (hb : p≤(271/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (278303423/226543750 : ℝ) (9809701431/4530875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0620 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0621 p ha hb X h he ht

#print axioms solution
