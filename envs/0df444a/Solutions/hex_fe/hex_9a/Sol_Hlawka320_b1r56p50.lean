-- Prove2me | solution 1 for Hlawka320.b1r56p50
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:45:27.477157+00:00
-- url     : https://prove2.me/submissions/ef67df3b-9bbe-47fa-bc31-975ffe7cdcd6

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

def gridExponentsRelative33d10n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112282486246, 10112282486249), (10224944051702, 10224944051705), (10337983045403, 10337983045406),
  (10451397836146, 10451397836149), (10565186812104, 10565186812107), (10679348380448, 10679348380451), (10793880966988, 10793880966991),
  (10908783015813, 10908783015816), (11024052988949, 11024052988952), (11139689366022, 11139689366025), (11255690643930, 11255690643933),
  (11372055336523, 11372055336526), (11488781974294, 11488781974297), (11605869104072, 11605869104075), (11723315288732, 11723315288735),
  (11841119106900, 11841119106903), (11959279152679, 11959279152682), (12077794035368, 12077794035371), (12196662379201, 12196662379204),
  (12315882823080, 12315882823083), (12435454020324, 12435454020327), (12555374638421, 12555374638424), (12675643358783, 12675643358786),
  (12796258876510, 12796258876513), (12917219900159, 12917219900162), (13038525151517, 13038525151520), (13160173365382, 13160173365385),
  (13282163289347, 13282163289350), (13404493683587, 13404493683590), (13527163320656, 13527163320659), (13650170985285, 13650170985288),
  (13773515474183, 13773515474186), (13897195595850, 13897195595853), (14021210170382, 14021210170385), (14145558029292, 14145558029295),
  (14270238015330, 14270238015333), (14395248982302, 14395248982305), (14520589794906, 14520589794909), (14646259328557, 14646259328560),
  (14772256469223, 14772256469226), (14898580113266, 14898580113269), (15025229167283, 15025229167286), (15152202547951, 15152202547954),
  (15279499181876, 15279499181879), (15407118005444, 15407118005447), (15535057964677, 15535057964680), (15663318015089, 15663318015092),
  (15791897121550, 15791897121553), (15920794258144, 15920794258147), (16050008408042, 16050008408045), (16179538563364, 16179538563367),
  (16309383725056, 16309383725059), (16439542902763, 16439542902766), (16570015114702, 16570015114705), (16700799387546, 16700799387549),
  (16831894756301, 16831894756304), (16963300264194, 16963300264197), (17095014962554, 17095014962557), (17227037910705, 17227037910708),
  (17359368175852, 17359368175855), (17492004832977, 17492004832980), (17624946964729, 17624946964732), (17758193661326, 17758193661329),
  (17891744020448, 17891744020451), (18025597147140, 18025597147143), (18159752153712, 18159752153715), (18294208159647, 18294208159650),
  (18428964291502, 18428964291505), (18564019682816, 18564019682819), (18699373474021, 18699373474024), (18835024812353, 18835024812356),
  (18970972851759, 18970972851762), (19107216752819, 19107216752822), (19243755682654, 19243755682657), (19380588814845, 19380588814848),
  (19517715329356, 19517715329359), (19655134412445, 19655134412448), (19792845256592, 19792845256595), (19930847060420, 19930847060423),
  (20069139028616, 20069139028619), (20207720371859, 20207720371862), (20346590306747, 20346590306750), (20485748055720, 20485748055723),
  (20625192846995, 20625192846998), (20764923914491, 20764923914494), (20904940497764, 20904940497767), (21045241841936, 21045241841939),
  (21185827197632, 21185827197635), (21326695820911, 21326695820914), (21467846973205, 21467846973208), (21609279921253, 21609279921256),
  (21750993937041, 21750993937044), (21892988297738, 21892988297741), (22035262285640, 22035262285643), (22177815188106, 22177815188109),
  (22320646297504, 22320646297507), (22463754911148, 22463754911151), (22607140331250, 22607140331253), (22750801864855, 22750801864858),
  (22894738823793, 22894738823796), (23038950524622, 23038950524625), (23183436288577, 23183436288580), (23328195441514, 23328195441517),
  (23473227313865, 23473227313868), (23618531240579, 23618531240582), (23764106561082, 23764106561085), (23909952619218, 23909952619221),
  (24056068763208, 24056068763211), (24202454345600, 24202454345603), (24349108723220, 24349108723223), (24496031257131, 24496031257134),
  (24643221312580, 24643221312583), (24790678258960, 24790678258963), (24938401469765, 24938401469768), (25086390322541, 25086390322544),
  (25234644198849, 25234644198852), (25383162484221, 25383162484224), (25531944568117, 25531944568120), (25680989843888, 25680989843891),
  (25830297708728, 25830297708731), (25979867563643, 25979867563646), (26129698813405, 26129698813408), (26279790866518, 26279790866521),
  (26430143135177, 26430143135180), (26580755035230, 26580755035233), (26731625986143, 26731625986146), (26882755410962, 26882755410965),
  (27034142736279, 27034142736282)
]

def supportGridRelative33d10n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative33d10n128[i.val]!⟩

theorem supportGridValidRelative33d10n128 : supportGridRelative33d10n128.Valid (33/23:ℚ) (33/23:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560500_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560500_0_valid : cap_relativeHlawka320Band1BoxCap560500_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560500_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560500_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560500_1_valid : cap_relativeHlawka320Band1BoxCap560500_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560500_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560500_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(2328131/100000000:ℚ),(53801/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560500_2_valid : cap_relativeHlawka320Band1BoxCap560500_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560500_2) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560500_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974284350339/5000000000000:ℚ),(58159/2500000:ℚ),(58159/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560500_3_valid : cap_relativeHlawka320Band1BoxCap560500_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560500_3) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560500_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560500_4_valid : cap_relativeHlawka320Band1BoxCap560500_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560500_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560500_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(2328131/100000000:ℚ),(648841/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560500_5_valid : cap_relativeHlawka320Band1BoxCap560500_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560500_5) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560500_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(648841/50000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560500_6_valid : cap_relativeHlawka320Band1BoxCap560500_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560500_6) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560500_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560500_7_valid : cap_relativeHlawka320Band1BoxCap560500_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560500_7) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560500_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(53801/20000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560500_8_valid : cap_relativeHlawka320Band1BoxCap560500_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560500_8) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560500 : ChartReplay 128 75 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative33d10n128 (by decide) (33/23:ℚ) 2591430107124503908528032415286204106092601754728138066868742576109553475148278759923887662657389203250318885007868124623489322112746578666930525492805052560609656472380374112790751783680978795624849512676233462602534225797150915961123612342728515822699913636751184668694190273878663353444888200246006886060238839301533970904846901090532495154879593990550513479151701719115149431542181874241806513445899931030347758524263532445252276683494506284714090530606158890200443446066158676480897346635505105226726725199706116970085924772079749808230157888173906922602749116686603555839217319056362476946885169694003638583156111003321900661251344851779423319358315196553612969105552702344828949146975175938933894010498938398460448892825562802525955050875982101368216112141775098318814008803065908677070225636510992587596364461973758303031883535749812875801912586204399991555860419973597820910537876116983501562245553189271727245482542618319647597505456968948649175747048009899217087253491450149149877233820712563436310316470064179140969381585824949188604935758119736034975824882877977032305890531174166820308223734685497285581479411856858664209380577329862930405061527843496766264571217933564703408839333571364734625396074725373697802947218019948263504755880933155292942476534628713458971984750284135495298457323791277828625017657284442939063074329341890284250162881041046423362787397733878704227796981973869267057123744500128226229897187313239019674472719310966940013209761332104734600713570793188991302685269130127079296789458143594379099608688080906125000116987143359782680374089292219246094702293530775303912468567022669054974657846883985054081048202795683454116230744438239981448787278253044850851649972919791158229993024614184309471538682511415758366923120141848909201015094836015803372250267144831101921871548483680291331182401070258558056294079264767460034096681041094754938671568772285599310752238189917625271145347781360738422756083893217009 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560500_0,cap_relativeHlawka320Band1BoxCap560500_1,cap_relativeHlawka320Band1BoxCap560500_2,cap_relativeHlawka320Band1BoxCap560500_3,cap_relativeHlawka320Band1BoxCap560500_4,cap_relativeHlawka320Band1BoxCap560500_5,cap_relativeHlawka320Band1BoxCap560500_6,cap_relativeHlawka320Band1BoxCap560500_7,cap_relativeHlawka320Band1BoxCap560500_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560500_0 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3588401370715101771770987505249735522997098335257037884845876751854588076112804720086463788628547441864358270604794851118247790306359154218924413840391561087815094905569004633126676318807829363309714611481273717337171658189833863096257878736728320 (-3519252005140625391143187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_1 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3586374007811261206158960332084162743674129063517744014723513393341573278353382901025364732546189851114734523833853052023353818511514332775053684059294364982003565642402868741183933057197806909440324750348987619959882603980045956308243596389871872 (-1758631885144093183343187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_2 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3593897637892991199603696611549429468786827358001361600520752976880146407724330089877730173708956533869742024816757401080925916086994948394548225127890535626535834072057591471177799848460205600844594748751837140147596151952782940727689102991520000 (-1762321219311915886065393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_3 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3593702520330035504734217874853883466444606080716004572328766561147423230487739435298256820311301125339909009779208609832244046938053912423887710202906154671630807417153234653415057458413533594319841737366391342108864707319438889723991049057825028 (-881112762578688871620579/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_4 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3593388264102954443560423670413781315386326725326276361949940255690530779904725000912383783884890297992934478191564814630376298175969581671402743036715685285936687240696820921663459371551369828012088836361691728012250154866267445862822025779441926 (-881035717808715913335471/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_5 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3592452293670801802824487761353825325448470007290053359844859558505220678225963837076839264817530461523452473146930334769093170400661241420429530705753841230271622641938523282329917574739367934055376281279865765573520404223728500697315545781883011 (-3523224958869341204589129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_6 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3591655596180729294036327771341203713883035708411407271864920786746724945225764837481475004091193597817727052548017672013794170369947324615496769204111354821856380515630142362904671458623562060396398312701749123252081807478067281966405425568641284 (-3522443530551870631673973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_7 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3593114667135755097778768166542695398025390935867094381309709093846030040306996077913648519980622727988922729160220712574104557603778040010024809554372640668841915608562418272171120800094219620323606523521281386838350662391327314439486095342924039 (-3523874498712893549093187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_8 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3593014542731536447370051273765717199578804138946287012132609475275687126145777784778435473945611542987614317644841034524540982863176287829774135433133961464111968930789703974224937477556317550758107226223671555187640984755936666199376154816377090 (-1761888165311068695271179/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_9 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3593280403760116555740623058554496673734267813880736995254986306253318270674642022439665238575299177803282830296305190232192481483421633535905689520875332686508155869900473678582697336251332475885140445976112944226735768880645974356259829935993094 (-352403712553371184182267/85150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_10 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3591641608978578782377893364891503558455736672085640211339534153332387476366025835675677562774464161032350543539169146704079225953684124512102154992867841072613108485964553775015273523957960097349192556023334345753256893730769071084650231677808902 (-1761214933448227863840393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_11 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3592890715619763187054580387673063527844061230136292551994019733489719388054997186568363156736346278650061989693973383404334706271949006022088319695657920229589580271197784491075872109596180107170959220411698925144206050717532624103793368050090114 (-1761827453626661763271179/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560500_12 : ReplayLeaf 75 9 := (decodeReplayLeaf 16 3593201221088726107453536275328610028284480263728383519949325189969588611162619189044123573861859996419724808460008769100234620912181011115067014646493990117871280734128649941459727410938386708317316412759915185208921331196092370514050945923747969 (-1761979777563655515496179/425750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560500 : ChartTree 75 9 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560500_0)
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560500_1)
        (.leaf leaf_relativeHlawka320Band1BoxCap560500_2)))
    (.split 2 false
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560500_3)
        (.leaf leaf_relativeHlawka320Band1BoxCap560500_4))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560500_5)
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560500_6)
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560500_7)
              (.leaf leaf_relativeHlawka320Band1BoxCap560500_8))))
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560500_9)
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560500_10)
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560500_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560500_12))))))

private def supportIndex_relativeHlawka320Band1BoxCap560500 {n : ℕ} (start : ℕ) (h : start+n≤75)
    (j : Fin n) : Fin 75 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560500_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560500.support (supportIndex_relativeHlawka320Band1BoxCap560500 0 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560500_through75 : ∀ j : Fin 11, ((model_relativeHlawka320Band1BoxCap560500.support (supportIndex_relativeHlawka320Band1BoxCap560500 64 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560500 : ∀ j, ((model_relativeHlawka320Band1BoxCap560500.support j).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560500 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560500_through64 a
    rwa [hEq] at hValid
  by_cases ht75 : j.val<75
  · let a : Fin 11 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560500 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560500_through75 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560500_0_valid : leaf_relativeHlawka320Band1BoxCap560500_0.Valid model_relativeHlawka320Band1BoxCap560500 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560500_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_1_valid : leaf_relativeHlawka320Band1BoxCap560500_1.Valid model_relativeHlawka320Band1BoxCap560500 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560500_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_2_valid : leaf_relativeHlawka320Band1BoxCap560500_2.Valid model_relativeHlawka320Band1BoxCap560500 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560500_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_3_valid : leaf_relativeHlawka320Band1BoxCap560500_3.Valid model_relativeHlawka320Band1BoxCap560500 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560500_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_4_valid : leaf_relativeHlawka320Band1BoxCap560500_4.Valid model_relativeHlawka320Band1BoxCap560500 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560500_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_5_valid : leaf_relativeHlawka320Band1BoxCap560500_5.Valid model_relativeHlawka320Band1BoxCap560500 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560500_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_6_valid : leaf_relativeHlawka320Band1BoxCap560500_6.Valid model_relativeHlawka320Band1BoxCap560500 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560500_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_7_valid : leaf_relativeHlawka320Band1BoxCap560500_7.Valid model_relativeHlawka320Band1BoxCap560500 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560500_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_8_valid : leaf_relativeHlawka320Band1BoxCap560500_8.Valid model_relativeHlawka320Band1BoxCap560500 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560500_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_9_valid : leaf_relativeHlawka320Band1BoxCap560500_9.Valid model_relativeHlawka320Band1BoxCap560500 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560500_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_10_valid : leaf_relativeHlawka320Band1BoxCap560500_10.Valid model_relativeHlawka320Band1BoxCap560500 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560500_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_11_valid : leaf_relativeHlawka320Band1BoxCap560500_11.Valid model_relativeHlawka320Band1BoxCap560500 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560500_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560500_12_valid : leaf_relativeHlawka320Band1BoxCap560500_12.Valid model_relativeHlawka320Band1BoxCap560500 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560500) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560500_12 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560500 : tree_relativeHlawka320Band1BoxCap560500.Valid model_relativeHlawka320Band1BoxCap560500 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band1BoxCap560500_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560500_1_valid,leaf_relativeHlawka320Band1BoxCap560500_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560500_3_valid,leaf_relativeHlawka320Band1BoxCap560500_4_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560500_5_valid,⟨leaf_relativeHlawka320Band1BoxCap560500_6_valid,⟨leaf_relativeHlawka320Band1BoxCap560500_7_valid,leaf_relativeHlawka320Band1BoxCap560500_8_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560500_9_valid,⟨leaf_relativeHlawka320Band1BoxCap560500_10_valid,⟨leaf_relativeHlawka320Band1BoxCap560500_11_valid,leaf_relativeHlawka320Band1BoxCap560500_12_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560500 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560500.orders model_relativeHlawka320Band1BoxCap560500.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560500,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560500.orders model_relativeHlawka320Band1BoxCap560500.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560500.orders model_relativeHlawka320Band1BoxCap560500.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560500.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560500_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560500.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560500.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560500,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560500.signs i (model_relativeHlawka320Band1BoxCap560500.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560500 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridRelative33d10n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative33d10n128,support_relativeHlawka320Band1BoxCap560500,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560500 valid_relativeHlawka320Band1BoxCap560500
private def cap_relativeHlawka320Band1BoxCap560501_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4984741212839/5000000000000:ℚ),(1489811/100000000:ℚ),(1489811/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560501_7_valid : cap_relativeHlawka320Band1BoxCap560501_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560501_7) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(41598643229/10000000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(41598643229/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560501_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(4969075579433/5000000000000:ℚ),(1486667/100000000:ℚ),(790727/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560501_8_valid : cap_relativeHlawka320Band1BoxCap560501_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560501_8) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(41598643229/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(41598643229/10000000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560501_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4963858085683/5000000000000:ℚ),(790727/25000000:ℚ),(1160733/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560501_9_valid : cap_relativeHlawka320Band1BoxCap560501_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560501_9) (p:=(131/40:ℚ)) (caps:=![⟨(41598643229/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560501 : ChartReplay 128 96 11 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative33d10n128 (by decide) (33/23:ℚ) 5639594196979726760997878811350500582096624263572840667258784013700466197739715618876439406251718783430679681933664367061813428870493947388248394780715985788141273848638296073990655894708347428316614060628712195929343724936750646057764362115156472111755003284833056018401210817270892268523080896210652841896737989883384317601347357438811335366365956381986450184624613354949975042929496402845571185015965531174081379417107107730121463206069358610410447334006457656663124934814103804844904980503637215919209641584554066633802312339742848291633863098986162308736485607891532636176445548688891657834480879710641541091094351219296378844539012229208774337638361586697029441274599382823203578355437831305618869720116760211683455217546555699143183134901448393711593478776583002892385941956809963766922893026399966547509108183093502405171007947379660100787520206718126694879797539314688457661587646273252065963116984142317278025406593068248941033775916796828907282017915350157651133928786795370908994593334031385598231234375366773359081088560395753711415297513216555784310825225910731014950808656360203847666843321953769951020295126524808674490656656206977546830117290370828135163266320752013334102110895611073700257013012551583549941539267547856951080606006605640067807625865469901611849540299342675223414768180298449617117622536351828786683078275664742575850763048447171365644735785272107955088676804462142247188043017774433290628072225456445583510857422134203613877575820868656146069045754261031041801310259752353234462372588002297722215147141662367510801852544564378295710176120011021395016361473505633148301478193512420389994003797789689951737260330661857423207626136815216421997243907026620117004328496550526612297248916520044915845785487721085090333639148974945538474186047708224537839402783891489824782512722607334655681328547334529210448820455670299865890971396282312333855798708325828046463860718113455753010158697165131694836874061792056705052599429137901958665731159040491414932830019736248829861872820366586003486125433167506222175238078550441530455287471504706990477352640976644720041191014567911690561295113812534794038630527697600280153803873173446420508910918778741566198190020386365591964102452051186684890739852303458112109146540649331196885960568485504441635743450800502843662002628792878899624243515194425295507720363980413393197161001528748960030748424075879796610535574602344496144275228625431880313173122955898228441843718708893769277308457840331187309079145379792864604 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560500_7,cap_relativeHlawka320Band1BoxCap560500_8,cap_relativeHlawka320Band1BoxCap560500_2,cap_relativeHlawka320Band1BoxCap560500_1,cap_relativeHlawka320Band1BoxCap560500_4,cap_relativeHlawka320Band1BoxCap560500_5,cap_relativeHlawka320Band1BoxCap560500_6,cap_relativeHlawka320Band1BoxCap560501_7,cap_relativeHlawka320Band1BoxCap560501_8,cap_relativeHlawka320Band1BoxCap560501_9,cap_relativeHlawka320Band1BoxCap560500_3]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560501_0 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3593577312730899260946246135765720082207237386627170071118989021762811844570836381756714677181827090913377159384573589627047288023016747008371284022351446627251133372666614984791019760094316361414526408003890475238901735309556936250942938160758915 (-3524328290624273136429561/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_1 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3575725709700579563141727183615108024483145504261592091977276811391171421718698376654086206740216717984380886466568245030796588820727516894070863607556206202373234702231738174848828892193272332211829270867154945448570781395998337849055577671028867 (-3506820658970535442073973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_2 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3593576922026928584712648859798572063673534351832304736341751586911241352858426081738907942437245391876798240701220552202219164594718147305917722058991446542284504324266869305588617245416533587299034065470707606570147055532229314775487310843404417 (-88108196931692804981679/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_3 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3575725266902746129699491612676063447203233985304972893820589710402900176635334666383200618147159648342113560022742974208853420535960901213394018623779372173304087342081103514780142162685498362950083246346160037442536023602327318797807635054485633 (-1753410132632761106790393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_4 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3593400271738319431815671236169700968136658419602293361095882676847446301366846074114678579302631524776574491332087635026356304710463612569962133761782687364471675017468113160845865376625600739874394719303559887685629737842678848727882947619602563 (-1762077328883457535718187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_5 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3578424432260699002283667239771224971996295190829312279700153606372588497401940775972652920808772895762522223885364973223331397312150094523868006558328336484007211832105555369836826962465356907648746991243043308211346294737686526673967644788379779 (-3509467362369461700173973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_6 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3593399854987417376814929668438563216898833931320725036644021292568397194972031283655055309367258557516437758232811828272344277747346343496899146431920623185053370815768307595181580735743134900905129523037727328393925270483406139647005773380116609 (-3524154207666316290773973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_7 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3578423989462865568843346034006621195158500186707350134465627453737443367030791832748378345190513540283136322824479097247581274940930023648839127724980051816319829003067586186872030676103276240367004026609831388621552333956903183745908597521096833 (-1754733506020604517915393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_8 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3582909974313380160078162405997245193296622189491765385339921455336396567835287621427041911106499220761615291335728329700884625062582016608874128345866888800055819697967136368988900950106683703056484700500668932335005144030690223119328009027027073 (-878466623455271081295579/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_9 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3594000705600455850783747327911178882334928800457243860175834474372254575132750553025212170759916556639111793035832944386584576439164324763204126245004860827865632686576648810080645134075658274977179984280966400763112272084751022568941342435348611 (-881185874404966269645579/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_10 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3594000288849553795792762660631043001462263630378406991006411867952061301093758937727183139975823384157307227724721076724968783452389205419821531059613733298377474374823754113497081425679109025084276420655550286962359644411621239071816405560021121 (-440592886286390642128341/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_11 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3581981323068944688402728689146133540174177413271603323546679241515702486513726300470715160403606086874814997035740577618163989420003405313737936163749979410128472651528536239435577779925662174965763953743948958753240269160251274283021243659513985 (-3512955734031304893085071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_12 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3593576895979997205976244298856796316584212196065748142501919123317718207235507774038366587427011424250645700531929579414950683707486812903156133176974315821568904263657542207519119297940574228250381999923675524578312121124708227026723938336288896 (-3524327839182687835823973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_13 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3575725266902746129699491612676063447203233985304972893820589710402900176635334666383200618147159648342113560022742974208853420535960901213397422134577789640562701406929711829065071881966859327844615853953806214770827976724915559218109092698427520 (-3506820246581835089873973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_14 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3593422906521687246746857151138663137449530780750145220523054431008823091899905618889602482920714221184571418882634221855803330465040787790322126197014666478297017069879366360593247867484775596925741915837119060411027575117299504592949921544388736 (-3524176839275479208723973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_15 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3578579020798430558454690405710248809745560485700781851317426528103601889632636733443136499114931741996002565886848872226403581267394316983669071207096133152831086172154791062273453308447193525570711135759697956399073019343098626526645654327488640 (-1754809478763320067121179/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_16 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3593986614210579796180195412843781202201016603613763281031093691580195296963191529854041477806118682283041549608749935235003899702404947124498398249196486510536971547141637809631365384690410598935140818936094182272532480485303283652402314975342855 (-1762364846388131285527893/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_17 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3590665943023005392615268344355572227231394727623332572661405593489478046853409766246524651467584976334886181687999858303988446655177789363812912900772335923821429792182791863536959364617533207300077532602836116597599404615208776317535676985823362 (-880368274028948088045579/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_18 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3591479102173708813794827479861605088435761260477047927164059939531000534591356076833382710957431809881078252729523815251406575141516373246381313019647716040356269055058553756820056469049958459993345630913156328748892928761645690548398081586749568 (-440283805463320885471227/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_19 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3584490814672599711763334398126746365577205582010005231324109170345553762268464013379365015911116615604060857899485149641852309937212258302618770411704001624040665910294588962130640768006686447689323512576925534294015700718044540722687416937967882 (-3515416884984059611223973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_20 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3593928216990429628069785680564120724359969345030454488422441548967279690543142684780679531996107976335304004910081553501370025495354850430951499972189037666541232170202147531031285757806971986282466383856530852384228190730705458132117779458519303 (-881168106401902148321643/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_21 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3590104397229418054881178071674814533376166423825900003501170110534224851019580413258398238159950992007540844512110305559452338347405931114879420588423829649479177660242657875610666016062209395785627280609407326190235206377944694034481856887292034 (-704184447437739523813983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_22 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3590934200369272291793036352021680889801701523692749376052369334352383509307356260142952997627452837731760233820088585902211183977838832109888348839592678615830932689012088419407737232628185565601445745499788102614399341561058149845423616759742592 (-880434014482708859878557/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_23 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3585335646891859262180549481745446229366010610691959101581744558615573434074712012115357273934278341554240021968833433783523498278411564887458018798374115907880855435797197268789015466854531772101688941439449215502467308614197084755927593772609802 (-274706675770636989/66523437500000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_24 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3589920037049120972589540366931901050027444575183800266268993068052795791056863786104170077669241594968895664716367450239351862307350237990126643926078452485239801242772417184319972749219603425719512804400811905959567057122876981599813018225176837 (-3520741438112557949485071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_25 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3594004821015613424148399233584638288096868760834032522956026233913815359209250552709232380574808166585896055413528187985698354421769295163372688539402877961846654862041073113515356038883467236013023357413228813903224642758977000152276277401698432 (-704949505424838825553983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_26 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3592605111017198532131960261693535404834347521296290686188895785869587262994141490088975613388573063131028209123884271542738185126751482466004280562867504374471830804372962033011791939066311052788855255324177787535687814318746970610679817834295562 (-3523374812069290862904759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_27 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3592753083634359593525312588165686941743061658092371267189152684488080260054647288904328905371423679247732382168240209162113070187401523435661108007627635828854922447635105178124568978142992625434327964610082847324251885673909019355812947246674186 (-3523519904410352491254759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_28 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3585716713497926250881504051776386008011074203799510797759319445697607678505368940246362823875807297484832911150049713449223263703197273268759396912318032449872398191362458311606978884539110079442265852577567575530466999586353964264888752696684810 (-1758309559741648788953757/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560501_29 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3588802467411397951638047600261800071050050407286092883582247613652653980967829388843991222540483235684922871924797252115692610983078321119413751220060159107287624063744034675075550588504789169988853243510678947593756127776313767126177324347388165 (-879911360088682768822971/212875000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560501 : ChartTree 96 11 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_3)))
          (.split 0 true
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_4)
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_7))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560501_8))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560501_9)
          (.leaf leaf_relativeHlawka320Band1BoxCap560501_10))
        (.leaf leaf_relativeHlawka320Band1BoxCap560501_11)))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_12)
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_13))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_14)
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_15)))
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.split 0 true
                  (.leaf leaf_relativeHlawka320Band1BoxCap560501_16)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560501_17))
                (.leaf leaf_relativeHlawka320Band1BoxCap560501_18))
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_19))
            (.split 2 true
              (.split 0 false
                (.split 0 true
                  (.leaf leaf_relativeHlawka320Band1BoxCap560501_20)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560501_21))
                (.leaf leaf_relativeHlawka320Band1BoxCap560501_22))
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_23))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560501_24))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560501_25)
          (.split 2 true
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_26)
              (.leaf leaf_relativeHlawka320Band1BoxCap560501_27))
            (.leaf leaf_relativeHlawka320Band1BoxCap560501_28)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560501_29)))

private def supportIndex_relativeHlawka320Band1BoxCap560501 {n : ℕ} (start : ℕ) (h : start+n≤96)
    (j : Fin n) : Fin 96 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560501_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560501.support (supportIndex_relativeHlawka320Band1BoxCap560501 0 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560501_through96 : ∀ j : Fin 32, ((model_relativeHlawka320Band1BoxCap560501.support (supportIndex_relativeHlawka320Band1BoxCap560501 64 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560501 : ∀ j, ((model_relativeHlawka320Band1BoxCap560501.support j).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560501 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560501_through64 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 32 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560501 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560501_through96 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560501_0_valid : leaf_relativeHlawka320Band1BoxCap560501_0.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560501_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_1_valid : leaf_relativeHlawka320Band1BoxCap560501_1.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560501_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_2_valid : leaf_relativeHlawka320Band1BoxCap560501_2.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560501_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_3_valid : leaf_relativeHlawka320Band1BoxCap560501_3.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560501_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_4_valid : leaf_relativeHlawka320Band1BoxCap560501_4.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560501_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_5_valid : leaf_relativeHlawka320Band1BoxCap560501_5.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560501_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_6_valid : leaf_relativeHlawka320Band1BoxCap560501_6.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560501_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_7_valid : leaf_relativeHlawka320Band1BoxCap560501_7.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560501_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_8_valid : leaf_relativeHlawka320Band1BoxCap560501_8.Valid model_relativeHlawka320Band1BoxCap560501 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560501_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_9_valid : leaf_relativeHlawka320Band1BoxCap560501_9.Valid model_relativeHlawka320Band1BoxCap560501 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560501_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_10_valid : leaf_relativeHlawka320Band1BoxCap560501_10.Valid model_relativeHlawka320Band1BoxCap560501 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560501_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_11_valid : leaf_relativeHlawka320Band1BoxCap560501_11.Valid model_relativeHlawka320Band1BoxCap560501 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560501_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_12_valid : leaf_relativeHlawka320Band1BoxCap560501_12.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560501_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_13_valid : leaf_relativeHlawka320Band1BoxCap560501_13.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560501_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_14_valid : leaf_relativeHlawka320Band1BoxCap560501_14.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560501_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_15_valid : leaf_relativeHlawka320Band1BoxCap560501_15.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560501_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_16_valid : leaf_relativeHlawka320Band1BoxCap560501_16.Valid model_relativeHlawka320Band1BoxCap560501 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560501_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_17_valid : leaf_relativeHlawka320Band1BoxCap560501_17.Valid model_relativeHlawka320Band1BoxCap560501 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560501_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_18_valid : leaf_relativeHlawka320Band1BoxCap560501_18.Valid model_relativeHlawka320Band1BoxCap560501 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560501_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_19_valid : leaf_relativeHlawka320Band1BoxCap560501_19.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560501_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_20_valid : leaf_relativeHlawka320Band1BoxCap560501_20.Valid model_relativeHlawka320Band1BoxCap560501 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560501_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_21_valid : leaf_relativeHlawka320Band1BoxCap560501_21.Valid model_relativeHlawka320Band1BoxCap560501 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560501_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_22_valid : leaf_relativeHlawka320Band1BoxCap560501_22.Valid model_relativeHlawka320Band1BoxCap560501 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560501_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_23_valid : leaf_relativeHlawka320Band1BoxCap560501_23.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560501_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_24_valid : leaf_relativeHlawka320Band1BoxCap560501_24.Valid model_relativeHlawka320Band1BoxCap560501 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560501_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_25_valid : leaf_relativeHlawka320Band1BoxCap560501_25.Valid model_relativeHlawka320Band1BoxCap560501 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560501_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_26_valid : leaf_relativeHlawka320Band1BoxCap560501_26.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560501_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_27_valid : leaf_relativeHlawka320Band1BoxCap560501_27.Valid model_relativeHlawka320Band1BoxCap560501 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560501_27 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_28_valid : leaf_relativeHlawka320Band1BoxCap560501_28.Valid model_relativeHlawka320Band1BoxCap560501 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560501_28 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560501_29_valid : leaf_relativeHlawka320Band1BoxCap560501_29.Valid model_relativeHlawka320Band1BoxCap560501 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560501) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560501_29 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560501 : tree_relativeHlawka320Band1BoxCap560501.Valid model_relativeHlawka320Band1BoxCap560501 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560501_0_valid,leaf_relativeHlawka320Band1BoxCap560501_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560501_2_valid,leaf_relativeHlawka320Band1BoxCap560501_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560501_4_valid,leaf_relativeHlawka320Band1BoxCap560501_5_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560501_6_valid,leaf_relativeHlawka320Band1BoxCap560501_7_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560501_8_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560501_9_valid,leaf_relativeHlawka320Band1BoxCap560501_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560501_11_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560501_12_valid,leaf_relativeHlawka320Band1BoxCap560501_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560501_14_valid,leaf_relativeHlawka320Band1BoxCap560501_15_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560501_16_valid,leaf_relativeHlawka320Band1BoxCap560501_17_valid⟩,leaf_relativeHlawka320Band1BoxCap560501_18_valid⟩,leaf_relativeHlawka320Band1BoxCap560501_19_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560501_20_valid,leaf_relativeHlawka320Band1BoxCap560501_21_valid⟩,leaf_relativeHlawka320Band1BoxCap560501_22_valid⟩,leaf_relativeHlawka320Band1BoxCap560501_23_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560501_24_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560501_25_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560501_26_valid,leaf_relativeHlawka320Band1BoxCap560501_27_valid⟩,leaf_relativeHlawka320Band1BoxCap560501_28_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560501_29_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560501 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560501.orders model_relativeHlawka320Band1BoxCap560501.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560501,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560501.orders model_relativeHlawka320Band1BoxCap560501.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560501.orders model_relativeHlawka320Band1BoxCap560501.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560501.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560500_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560501_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560501_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560501_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560500_3_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560501.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560501.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560501,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560501.signs i (model_relativeHlawka320Band1BoxCap560501.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560501 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridRelative33d10n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative33d10n128,support_relativeHlawka320Band1BoxCap560501,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560501 valid_relativeHlawka320Band1BoxCap560501
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(33/10 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560500 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560501 p ha hb X h he ht

#print axioms solution
