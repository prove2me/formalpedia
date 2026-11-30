-- Prove2me | solution 1 for Hlawka320.b0r56p99
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:52:13.421139+00:00
-- url     : https://prove2.me/submissions/802114a2-de6e-4170-8d6c-4b481ad8bdd3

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

def gridExponentsRelative2069d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113312110482, 10113312110485), (10227018307741, 10227018307744), (10341116915095, 10341116915098),
  (10455606275763, 10455606275766), (10570484752483, 10570484752486), (10685750727128, 10685750727131), (10801402600351, 10801402600354),
  (10917438791219, 10917438791222), (11033857736876, 11033857736879), (11150657892200, 11150657892203), (11267837729477, 11267837729480),
  (11385395738079, 11385395738082), (11503330424155, 11503330424158), (11621640310324, 11621640310327), (11740323935377, 11740323935380),
  (11859379853996, 11859379853999), (11978806636460, 11978806636463), (12098602868382, 12098602868385), (12218767150430, 12218767150433),
  (12339298098074, 12339298098077), (12460194341324, 12460194341327), (12581454524484, 12581454524487), (12703077305908, 12703077305911),
  (12825061357759, 12825061357762), (12947405365783, 12947405365786), (13070108029076, 13070108029079), (13193168059867, 13193168059870),
  (13316584183296, 13316584183299), (13440355137209, 13440355137212), (13564479671948, 13564479671951), (13688956550146, 13688956550149),
  (13813784546536, 13813784546539), (13938962447750, 13938962447753), (14064489052138, 14064489052141), (14190363169577, 14190363169580),
  (14316583621292, 14316583621295), (14443149239682, 14443149239685), (14570058868143, 14570058868146), (14697311360900, 14697311360903),
  (14824905582843, 14824905582846), (14952840409363, 14952840409366), (15081114726191, 15081114726194), (15209727429249, 15209727429252),
  (15338677424492, 15338677424495), (15467963627759, 15467963627762), (15597584964633, 15597584964636), (15727540370290, 15727540370293),
  (15857828789363, 15857828789366), (15988449175806, 15988449175809), (16119400492757, 16119400492760), (16250681712405, 16250681712408),
  (16382291815865, 16382291815868), (16514229793048, 16514229793051), (16646494642537, 16646494642540), (16779085371467, 16779085371470),
  (16912000995405, 16912000995408), (17045240538230, 17045240538233), (17178803032024, 17178803032027), (17312687516953, 17312687516956),
  (17446893041160, 17446893041163), (17581418660659, 17581418660662), (17716263439221, 17716263439224), (17851426448278, 17851426448281),
  (17986906766816, 17986906766819), (18122703481273, 18122703481276), (18258815685446, 18258815685449), (18395242480388, 18395242480391),
  (18531982974318, 18531982974321), (18669036282524, 18669036282527), (18806401527271, 18806401527274), (18944077837716, 18944077837719),
  (19082064349814, 19082064349817), (19220360206232, 19220360206235), (19358964556267, 19358964556270), (19497876555759, 19497876555762),
  (19637095367010, 19637095367013), (19776620158702, 19776620158705), (19916450105819, 19916450105822), (20056584389569, 20056584389572),
  (20197022197303, 20197022197306), (20337762722445, 20337762722448), (20478805164416, 20478805164419), (20620148728560, 20620148728563),
  (20761792626072, 20761792626075), (20903736073929, 20903736073932), (21045978294819, 21045978294822), (21188518517077, 21188518517080),
  (21331355974610, 21331355974613), (21474489906840, 21474489906843), (21617919558632, 21617919558635), (21761644180234, 21761644180237),
  (21905663027214, 21905663027217), (22049975360397, 22049975360400), (22194580445804, 22194580445807), (22339477554593, 22339477554596),
  (22484665963002, 22484665963005), (22630144952286, 22630144952289), (22775913808666, 22775913808669), (22921971823269, 22921971823272),
  (23068318292074, 23068318292077), (23214952515855, 23214952515858), (23361873800135, 23361873800138), (23509081455124, 23509081455127),
  (23656574795672, 23656574795675), (23804353141220, 23804353141223), (23952415815743, 23952415815746), (24100762147707, 24100762147710),
  (24249391470019, 24249391470022), (24398303119973, 24398303119976), (24547496439211, 24547496439214), (24696970773672, 24696970773675),
  (24846725473545, 24846725473548), (24996759893228, 24996759893231), (25147073391279, 25147073391282), (25297665330374, 25297665330377),
  (25448535077265, 25448535077268), (25599682002733, 25599682002736), (25751105481554, 25751105481557), (25902804892446, 25902804892449),
  (26054779618041, 26054779618044), (26207029044834, 26207029044837), (26359552563149, 26359552563152), (26512349567100, 26512349567103),
  (26665419454548, 26665419454551), (26818761627070, 26818761627073), (26972375489914, 26972375489917), (27126260451968, 27126260451971),
  (27280415925720, 27280415925723)
]

def supportGridRelative2069d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2069d640n128[i.val]!⟩

theorem supportGridValidRelative2069d640n128 : supportGridRelative2069d640n128.Valid (2069/1429:ℚ) (2069/1429:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (517/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2392590171843/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (414207616257/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12392590171843/10000000000000 : ℝ) ^ (517/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12392590171843/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(517/160:ℚ)) ⟨12392590171843, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14049420636871/10000000000000 : ℝ) ^ (517/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14049420636871/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(517/160:ℚ)) ⟨14049420636871, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (517/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(30345317/25850000:ℚ),(6712233/2937500:ℚ),(709413/1000000:ℚ),(2392590171843/10000000000000:ℚ),(414207616257/2500000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560990_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001621/5000000000000:ℚ),(63667/100000000:ℚ),(298833/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_0_valid : cap_relativeHlawka320Band0BoxCap560990_0.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_0) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(1285841109/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1285841109/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001621/5000000000000:ℚ),(298833/100000000:ℚ),(298833/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_1_valid : cap_relativeHlawka320Band0BoxCap560990_1.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_1) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(3018773217/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998530214121/5000000000000:ℚ),(533999/100000000:ℚ),(298807/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_2_valid : cap_relativeHlawka320Band0BoxCap560990_2.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_2) (p:=(517/160:ℚ)) (caps:=![⟨(1285841109/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1285841109/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(3018773217/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998530214121/5000000000000:ℚ),(533999/100000000:ℚ),(31831/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_3_valid : cap_relativeHlawka320Band0BoxCap560990_3.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_3) (p:=(517/160:ℚ)) (caps:=![⟨(1285841109/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1285841109/10000000000000:ℚ),(1285841109/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1285841109/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498530351947/2500000000000:ℚ),(8343/1562500:ℚ),(8343/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_4_valid : cap_relativeHlawka320Band0BoxCap560990_4.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_4) (p:=(517/160:ℚ)) (caps:=![⟨(1285841109/10000000000000:ℚ),(1285841109/10000000000000:ℚ)⟩,⟨(1285841109/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1285841109/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(3018773217/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4986257073449/5000000000000:ℚ),(37323/12500000:ℚ),(1248851/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_5_valid : cap_relativeHlawka320Band0BoxCap560990_5.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_5) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001621/5000000000000:ℚ),(298833/100000000:ℚ),(349567/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_6_valid : cap_relativeHlawka320Band0BoxCap560990_6.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_6) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4986257073449/5000000000000:ℚ),(1248851/50000000:ℚ),(37323/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_7_valid : cap_relativeHlawka320Band0BoxCap560990_7.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_7) (p:=(517/160:ℚ)) (caps:=![⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001621/5000000000000:ℚ),(349567/25000000:ℚ),(298833/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_8_valid : cap_relativeHlawka320Band0BoxCap560990_8.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_8) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4986257074877/5000000000000:ℚ),(1248851/50000000:ℚ),(1397109/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_9_valid : cap_relativeHlawka320Band0BoxCap560990_9.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_9) (p:=(517/160:ℚ)) (caps:=![⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(349567/25000000:ℚ),(349567/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_10_valid : cap_relativeHlawka320Band0BoxCap560990_10.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_10) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560990_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4986257074877/5000000000000:ℚ),(1397109/100000000:ℚ),(1248851/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560990_11_valid : cap_relativeHlawka320Band0BoxCap560990_11.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560990_11) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(56697467059/5000000000000:ℚ),(56697467059/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560990 : ChartReplay 128 103 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2069d640n128 (by decide) (2069/1429:ℚ) 194152472196659138022237062877273600818584408506477407163953838061810873426393708831062213189924687489737742182366476609473727360613941982963150931422921485023640802214806838423522938869048160058308516838853043391894017391858151129467871882099343674318682579413435070639380138253339355605029893482669313558212526629894363736363214582557058558436359115052001920036483292152278310810867402627305547879841216033320820387955045002351660465925861360123690306146383599229511786534617392335089048838217888034703002116459272012442900673161372758297469209411964570582085789861022674942493185835090386526282803308942316614302012659572773582286400408210584337740059551262558434360925185524887125448961576059780578863341639599357406924434293127973258608538893754144626134200573313299356378537156315493821921355987095080205299456539129132183883132030563629099206310015658101796454982528479090392515648223469306815174608677448254615176593402731550490609150433207149591880287612384903955559316771394402127593699953627364838511096176814707775377933026804698956114835247652221362316043075270378770233492465164286604914643544059985715038343874871691349287033981155387531054101991035022194975628325211973787809864771394203202207547720370431102952168420222677665389656427777840523579585338050861829361987014986404811084471035547268217007885451213318565806322462756596928451074764504085301716968264012556496745675460073080568152560439910374124293792236206318459306451572343987648389940133004514284723875031306995939816105142185550065140071132214361632674983706378272232375937386899649319331011036832208637087236917788242309899531955432201104191170866375504452901051196987600448766012331491214043596494027937230060162998958717225777207386214836228075023383297440567848497201585803762233724608449828774746835049624940449211494377576702584110858894260150995077329082396524823952091219710095476722121365216501883196310618540751093963986395587314498682721453184878413972327676886972513535495103035778729793975049310137960395576011461602453142125218072457636557698397576848832747004248359671692931551772312913187114225331396220643261879479254248111145930886665160941229157688295347068162802435202041779067948213319168498887322422012268069887926731817835469690469260657528123289987581540481704276241752158200418296967691393561187901209379684030855438671032029965723861794933736041575114984683152706451219239493643039150364616902601322888224070038122258294368743581659570377118598407249131289345958755841951422798647501357125784157708664058369335269800448137606072724548816382160780428544363948295994344707813540958535495957773119230621214866692624513616122402549613129663190043103168095910141153 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560990_0,cap_relativeHlawka320Band0BoxCap560990_1,cap_relativeHlawka320Band0BoxCap560990_2,cap_relativeHlawka320Band0BoxCap560990_3,cap_relativeHlawka320Band0BoxCap560990_4,cap_relativeHlawka320Band0BoxCap560990_5,cap_relativeHlawka320Band0BoxCap560990_6,cap_relativeHlawka320Band0BoxCap560990_7,cap_relativeHlawka320Band0BoxCap560990_8,cap_relativeHlawka320Band0BoxCap560990_9,cap_relativeHlawka320Band0BoxCap560990_10,cap_relativeHlawka320Band0BoxCap560990_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560990_0 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510389717265565258894869211867867710655710538231055944889700427781634120079034972460697505094803143728412546047135703926589829527993684938394270401163460347569911551766408445002241092231164069881467283996099385419370643063006418875277321279053953 (-32661085655711031733023/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_1 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510440065983919681264186046655845184247069872831307961337406426399739553637934187154070767552182018013070317314065763669891108837267335139136777355279444187995872546518668624148014820277402324835158470496820599668075853806120174432024395377094785 (-65323106271034312722717/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_2 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510518050496466228763970069420687891767706539864540167714778318331675371742645335719037853761289082246051417795659064068573145222001677563281818001408528243191734262361350037387773978701863934891783097411123563808173337490499518230069137986257154 (-65324558892818565166467/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_3 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510323193402824836868771672715051514198884432013142960442203373991927860721107511293602806570979504510037597615208586812047067559709357591187568639107387998756225378957934184540310495158416846419543523527043318724257625214355466937142818706604163 (-8165116653428174070861/2019531250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_4 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510549098438669574184976293684685250467108736943924241569947800026267590352902897222039886526752035556522068828861120182728032873241994404493042636615233399546821135214739666856513205957115791188707663310013765038069555154406023240908013193363716 (-65325135419664097028967/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_5 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510369088095913071457392750545055181487665434017361074852371769989044456162960214739744944885480360438800062248774443139916237773342864314284554583660821489682700211213733149220535660822519435580742994376048537884209077030509240328766791219392643 (-8165223264385383096537/2019531250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_6 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510551156146248320271684976019554561086484115482564975513177888485357908228371812659214496870428072507319677007446675295529081974277513289524135403358038017923702030646154231443767498507129348092252318842341205382283876247043525725216860038463748 (-65325173997078201794811/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_7 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510388961904555255789863382051856871124787090830173129289293325544338277896225780071240381077179063876502299501858197944788933048764741198644172785148267481759132234441986479899964506808206888953155879462422485079440642144477460888689157245874307 (-10451544837689027211/2585000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_8 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510338821561651591874286215980235404105165863469060872901253975309208023960966232101047088835464232131110250513511157796463400228352759779649244550048485414553165984196734836468641694134524368868013001105233099218392520151526279268601129564078340 (-65321221964788895247717/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_9 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510451500586794772718729593689296607379365696517017127169984894918171421957996638174851546564296294202595629549294884902633286828287405193420748790656072553426788444942262026290127275147755765674921562481988948768060541646761399646313523658326276 (-32661659388118252717617/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_10 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3503044065865943672962812301546840952011586634163366816261165634360251594895269116378240746010060016622416484038843485863022227316717546225919282698040323591316909602942081462627579149571425744532669427166443969104263185796899996782269468603285761 (-8148184989814993209327/2019531250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_11 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3506123620609747815724300168658343549754028822191022674871329278405839019144540831543180833389621515022177457927742532225017225795699341876303697337211010909272561167031745918297359639962235584590148326652827193607036446686813531417006617333039361 (-65242784235747734315241/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_12 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510043970298447331869235953859329145316820924332608763834878900857739735778395433736709280792089399816410961014112722826605837580029040477829347954477105512866340534512622700407637741940247410268140724090121091804584040322832018594995138884927616 (-32657868229857820756671/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_13 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3501673476336810091067882668037072781958715331065407238248833313845350276825284539853961322600629494341481821362742697897856213767513561690236558472077794112184088971862767763500482048083506777313834462991073700904664176302940722753565071977623680 (-32579988050230076139273/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_14 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3510011620009675714402956642611993902645575421017525643198957150000533375997644686651144945798092522333593825650259376422382551826824960862937286391128126619608657890764668744547892681538828660072445844100341764331620040545387255825456652306055432 (-32657567309265666550449/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_15 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3509819393656102889029247210220284801845067154462712406873192178191975280622749605552231252432712926947552408756212759742523810293988282373920597875635687679585534786142174877237410931817008429031746032067472862237923819613431658844155508582744328 (-65311556533781279356671/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_16 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3509679547681531594990532436747592333109743973947088229970021394162837260286358921851141210067096692108407208947888156099960042450148786174970171035842419870540335675618180281324547308579924152245865979425734153471062475545498089972113498508554370 (-20898865709487811059/5170000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_17 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3504349902723670651085535659488185837286621144892511375498815968712247859025099441689820691602275545853482096344509915636374109893741983565806367491161297318442742253533960699785767568668305140307966337979031920900776891544940454426779511239897218 (-13041955906546948902339/3231250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_18 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3506308658010260487150408417831783145016817997798193769663865242062095246507384638247073049476578618942156500818896429501577872261495639659937046076134677719163222144374582675160849252246267121179916836475796290348131458697306580978908344041492610 (-32623114309140988495551/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560990_19 : ReplayLeaf 103 12 := (decodeReplayLeaf 16 3507564406618945839825937156736006445910421392366057642135974721558090166467079028938250388009306477045320745534525049559125553901164990033496668203941266961719246529189521946323832033172011675753858053236212917629697568338567032646836956842356866 (-130539193293948710294403/32312500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560990 : ChartTree 103 12 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.split 1 true
              (.split 0 false
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560990_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560990_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560990_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560990_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560990_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560990_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560990_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560990_7)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560990_8)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560990_9))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560990_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap560990_11))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560990_12)
            (.leaf leaf_relativeHlawka320Band0BoxCap560990_13)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560990_14))
      (.leaf leaf_relativeHlawka320Band0BoxCap560990_15))
    (.split 1 false
      (.split 2 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560990_16)
          (.leaf leaf_relativeHlawka320Band0BoxCap560990_17))
        (.leaf leaf_relativeHlawka320Band0BoxCap560990_18))
      (.leaf leaf_relativeHlawka320Band0BoxCap560990_19))

private def supportIndex_relativeHlawka320Band0BoxCap560990 {n : ℕ} (start : ℕ) (h : start+n≤103)
    (j : Fin n) : Fin 103 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560990_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560990.support (supportIndex_relativeHlawka320Band0BoxCap560990 0 (by decide) j)).witness).Valid supportGridRelative2069d640n128 (2069/1429:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560990_through103 : ∀ j : Fin 39, ((model_relativeHlawka320Band0BoxCap560990.support (supportIndex_relativeHlawka320Band0BoxCap560990 64 (by decide) j)).witness).Valid supportGridRelative2069d640n128 (2069/1429:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560990 : ∀ j, ((model_relativeHlawka320Band0BoxCap560990.support j).witness).Valid supportGridRelative2069d640n128 (2069/1429:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560990 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560990_through64 a
    rwa [hEq] at hValid
  by_cases ht103 : j.val<103
  · let a : Fin 39 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560990 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560990_through103 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560990_0_valid : leaf_relativeHlawka320Band0BoxCap560990_0.Valid model_relativeHlawka320Band0BoxCap560990 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560990_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_1_valid : leaf_relativeHlawka320Band0BoxCap560990_1.Valid model_relativeHlawka320Band0BoxCap560990 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560990_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_2_valid : leaf_relativeHlawka320Band0BoxCap560990_2.Valid model_relativeHlawka320Band0BoxCap560990 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560990_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_3_valid : leaf_relativeHlawka320Band0BoxCap560990_3.Valid model_relativeHlawka320Band0BoxCap560990 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560990_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_4_valid : leaf_relativeHlawka320Band0BoxCap560990_4.Valid model_relativeHlawka320Band0BoxCap560990 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560990_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_5_valid : leaf_relativeHlawka320Band0BoxCap560990_5.Valid model_relativeHlawka320Band0BoxCap560990 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560990_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_6_valid : leaf_relativeHlawka320Band0BoxCap560990_6.Valid model_relativeHlawka320Band0BoxCap560990 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560990_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_7_valid : leaf_relativeHlawka320Band0BoxCap560990_7.Valid model_relativeHlawka320Band0BoxCap560990 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560990_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_8_valid : leaf_relativeHlawka320Band0BoxCap560990_8.Valid model_relativeHlawka320Band0BoxCap560990 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560990_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_9_valid : leaf_relativeHlawka320Band0BoxCap560990_9.Valid model_relativeHlawka320Band0BoxCap560990 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560990_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_10_valid : leaf_relativeHlawka320Band0BoxCap560990_10.Valid model_relativeHlawka320Band0BoxCap560990 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560990_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_11_valid : leaf_relativeHlawka320Band0BoxCap560990_11.Valid model_relativeHlawka320Band0BoxCap560990 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560990_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_12_valid : leaf_relativeHlawka320Band0BoxCap560990_12.Valid model_relativeHlawka320Band0BoxCap560990 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560990_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_13_valid : leaf_relativeHlawka320Band0BoxCap560990_13.Valid model_relativeHlawka320Band0BoxCap560990 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560990_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_14_valid : leaf_relativeHlawka320Band0BoxCap560990_14.Valid model_relativeHlawka320Band0BoxCap560990 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560990_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_15_valid : leaf_relativeHlawka320Band0BoxCap560990_15.Valid model_relativeHlawka320Band0BoxCap560990 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560990_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_16_valid : leaf_relativeHlawka320Band0BoxCap560990_16.Valid model_relativeHlawka320Band0BoxCap560990 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560990_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_17_valid : leaf_relativeHlawka320Band0BoxCap560990_17.Valid model_relativeHlawka320Band0BoxCap560990 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560990_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_18_valid : leaf_relativeHlawka320Band0BoxCap560990_18.Valid model_relativeHlawka320Band0BoxCap560990 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560990_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560990_19_valid : leaf_relativeHlawka320Band0BoxCap560990_19.Valid model_relativeHlawka320Band0BoxCap560990 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560990) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560990_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560990 : tree_relativeHlawka320Band0BoxCap560990.Valid model_relativeHlawka320Band0BoxCap560990 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560990_0_valid,leaf_relativeHlawka320Band0BoxCap560990_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560990_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560990_3_valid,leaf_relativeHlawka320Band0BoxCap560990_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560990_5_valid,leaf_relativeHlawka320Band0BoxCap560990_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560990_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560990_8_valid,leaf_relativeHlawka320Band0BoxCap560990_9_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560990_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560990_11_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560990_12_valid,leaf_relativeHlawka320Band0BoxCap560990_13_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560990_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560990_15_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560990_16_valid,leaf_relativeHlawka320Band0BoxCap560990_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560990_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560990_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560990 (p : ℝ) (hpa : (517/160 : ℝ)≤p) (hpb : p≤(2069/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (30345317/25850000 : ℝ) (6712233/2937500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560990.orders model_relativeHlawka320Band0BoxCap560990.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560990,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560990.orders model_relativeHlawka320Band0BoxCap560990.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560990.orders model_relativeHlawka320Band0BoxCap560990.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560990.caps j).Valid (517/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560990_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560990.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560990.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560990,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560990.signs i (model_relativeHlawka320Band0BoxCap560990.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560990 p (517/160 : ℝ) (2069/640:ℚ) (2069/1429:ℚ) supportGridRelative2069d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2069d640n128,support_relativeHlawka320Band0BoxCap560990,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560990 valid_relativeHlawka320Band0BoxCap560990
private def cap_relativeHlawka320Band0BoxCap560991_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(5000000001621/5000000000000:ℚ),(298833/100000000:ℚ),(63667/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560991_3_valid : cap_relativeHlawka320Band0BoxCap560991_3.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560991_3) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1285841109/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1285841109/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560991_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998530214121/5000000000000:ℚ),(298807/100000000:ℚ),(533999/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560991_5_valid : cap_relativeHlawka320Band0BoxCap560991_5.Valid (517/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560991_5) (p:=(517/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1285841109/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3018773217/2500000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(1285841109/10000000000000:ℚ)⟩,⟨(3018773217/2500000000000:ℚ),(3018773217/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560991 : ChartReplay 128 178 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2069d640n128 (by decide) (2069/1429:ℚ) 386182054256781858916138215786515371249851508595293512099224339772790677456534108971952776880062596342679593381954584720811133542898433826298096621290431543930570803976285657783036430773854891531799724309039105505843203153584588644772371996456961635871326605512121229161989016062429425575120641040867942736362300311766307037852945508121493393636742738730958110225116368962319896412598969100919246413061202622252119568722608062753707743523121221727433357353261771135004740502689878918262957651603131027173910842647853961174081598569229287788908828852081827449266295248483201464687745849603515324642397040423592995348028453363535288471016154233347999779881484910859185618605736113219422919554853158890289084649164350506418572003776649843130048236124313945793994855168434535682933634039756582797377647583284634063436975479492950362357005115885054269969476423481615942387248215819060403772025320502348642837371605427817911344511570831394119597738578273699828735311316496948533369957182467703604726884464354047045140734588342844514333281102625219716759113826782256382498721440827235062727116754643972266161220382945398635563632507592465485500290343110387109592713597224262052570889478718184003839986664449923527934208499340812987407423244862679720591155354553026673057677443786640782138468175188822686355989264611047794661619929569996168561932016809883044935170175987318329765129944387133201462965640985488146172548478308164521484124544436679141152729644702826996355785615010556071827350381294564519714334697471843876431738660545592880409143301255224892357402627215258965380015870265322071347652306294086704833628731371222021142558189326359161339240807708269148804075539409463952293202457443727544452923905543754418753901096896984498376634530351077317102194930686258200485333932368390849631779358206414905147490099450394406048428724419731444236540976594633288921787454665149575573066760766994037972897175082540007265434633577793249359137745892013256108551598354071858858925612744499062919712571831957061227494488094237456312713833633236340346077549923288841068087005446966619873683247138634301567492979434245680952238753298598442021575536185224276007795115107835491929691220062760012764987259126540052895996093848003967587497525637423211420151372839102229410168561969701351556851516370896362241225262263075980584288242526040934835466431164733126301641788058658419579395508634261076429999490978767450207345267732575806204615738363463495450516009252329614609196951979867913289531840873724358387128495438610350835861353456518661636615561836455244083002912238326633491798362729139807468480493996167240408908725517925569392583306647633799011235863571390791629028732935451447052266870358441513182663984941978204678034734050290517028970168532275904713359207584035737278925859900515907131310890668192636243179450857877359738140328850463119746028990859700303793006616361309462234063247836307739596974229548071957448811928412482817336738226078952731563907863272392347127087076915811716913621756045414980835975253847918867851106172875424640020510789269418416552166223369596752996179240220224763871107371954619876313674037491032163915257190488681438809035490194302754321709515297109327420103429776644632598799672901066993482561822245336079837416894618323027999581009419657263417905660630847665785487557493815116610556277810058867422314801338203943673035839641543361372387217935769815470958331072936084834735726913607204366510083542364209259578810482067172243313931047336600179441405710197230288192166066999285497891328118930550776257819232319166772042694575702631263675851634342381351557812174838100198680287218106320160486865431693974160721746915251141128520630268001691909865690735802173590263334762618072109785073561390406315470416173290810337523613274036160555191903563837219636064344479262675441187990887569152113243339229406138360172309008433238599116846298274413826654831592068338054740955218570404647768373543182779979435522361879307625317783035961107691897730339308363923035355400375724454378671216869467930910519318000825243684791400609930081804376041886502279156921785069092094423057354979864769153466165976984263393746864225040227857002386185856147788772536405140530754551910483564052264539972367822256595093965756548416811285366279156455983923711887740716545132693085747896065940838136245097087104285482476323425385802648262610350370558272181875311772607191015155191127924954896248373123698957926530326521291458743484902906194729455501679609077959724383112594937586211836130383436259791468409764989569336933679516364345112018654273644552068492119816829401700214653923351623937349528498343143398148049171673173224 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560990_0,cap_relativeHlawka320Band0BoxCap560990_1,cap_relativeHlawka320Band0BoxCap560990_2,cap_relativeHlawka320Band0BoxCap560991_3,cap_relativeHlawka320Band0BoxCap560990_3,cap_relativeHlawka320Band0BoxCap560991_5,cap_relativeHlawka320Band0BoxCap560990_4,cap_relativeHlawka320Band0BoxCap560990_5,cap_relativeHlawka320Band0BoxCap560990_7,cap_relativeHlawka320Band0BoxCap560990_8,cap_relativeHlawka320Band0BoxCap560990_9,cap_relativeHlawka320Band0BoxCap560990_10,cap_relativeHlawka320Band0BoxCap560990_11,cap_relativeHlawka320Band0BoxCap560990_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560991_0 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510425662030867473605847575023009457087067640264805061216922128221334702023456844141281284786923832657350722851321041183300483162263288510589401636661609635844842710400255645315507816136065173184584508768807498277273900336419125692919017092300929 (-65322837573441750500421/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_1 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510356715803508885206100837177068845543866966398355733289462955511502408613817928945821969357870972509483076100024079885170506382350862529821277643187479964448063480122113525870995110140829635365812766723865079351209765648447868750152230799548545 (-65321556065004255087921/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_2 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510524952933281847373445911884985555654912239571304514157548583900757456606426030739100427723125956932583725782470360371776854859091901397020599742184265775562232711627827821967762792725694223791242108740696126183391295175635554416932605980565633 (-65324686322902414187079/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_3 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510586527879060416622645531879747515190891772376993821154903985879422670124431692032793075446431117454184376850470456841428555751211174615201742522891559428017525814216599956900549450579245066137787917261694289667872476345647940678103087459303682 (-8165728964974758102111/2019531250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_4 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510361378204224948586421537299168857328762464756393720206618948121315582539211892061555354768098490803716874850471528290923524525325021613491865783226872137154239371771865028146804842059068221606295287080990170277428734517340300399280025882488963 (-32660821212927077787921/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_5 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510553057572239024572387785305513157915878078993511465042434417477457415907845592335953398937070420621246450272125523595494576028079002400233145030535459668477930415869343299924255062793604234699449318677022538731505223866295550239138572709626118 (-6532521034121594789439/1615625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_6 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510422067554337383479884024463619030844409144164501340899006923174013642398660835988099057928253459631198320602624541063601568066316944513468843055483825930812889554571687577251907167928369849624862247213734082571678526889079539452996059933634691 (-65322771532834291085217/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_7 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510374583998434479250952474497561419537182626206878338652757713017500061786837499338035816446090394163611268509672266802130428378408242812631918533969320318718779628119621278202724390032294751915244052083387319210094088568411239623255098699514118 (-65321887342211390819811/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_8 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510433267734829842852540409137601606424738490907771037323142628436325828291780855968418014080026732349491661917451723717251770075371687233817937606722078643231685881000747651564963357681999019089651870366592362086634875130156944318221118352359686 (-65322980138187257207109/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_9 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510344890496662385046587708479583719775291657624250757646019492301511674616370769478084010182460192519066374457737968647617709096153555034141224367972249946309085349000843463623592879276492816303924574431950041046299935138068971662227630030893187 (-65321334832644255320013/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_10 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510509220586729473245440676349716141590746151804117221813533968587760026891243652304259321441671206619475414482374986363148492708561936140110163951619567278254140662828378997474230085645895218340221955490102893941077745781393168610279658280226947 (-13064878686700418119503/3231250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_11 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510431757012810055992745979705062558755366176624626076434645026503429850537304308398287176457657355568729757611437100781991575495513415502513583804325890427609013224871302099000294106513372250703623421631049599373224094876729451842254563104182403 (-32661475949381853868851/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_12 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510472259991102983524414749913982838619349799969722661433733115272812286475721001274674442389350856888047314993748860246130001066590401506274813502022908518531169604382182935610271069532405959057303391423452586632426163317431998851793620828913926 (-65323705960642435299579/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_13 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510603145821279807333898125590990951170514929677438951549227657662267299510606299360860372233968336965813548664484414870064440439928232937891002456002802430218784794867641073735201786891827193405357847160417842938640100691793524921324973134151942 (-65326141342218117843969/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_14 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510539174557814096901093853856511176987991838281872494860129974506872439089936387559046224286603919829374382257462615347611629568054923918051892340555931059743189621758088093561422109696733243745169114956690150143928198022050406455759912271839494 (-32662476046766644054797/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_15 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3505659151729407297564338267806400211903676288466339726392413378923847234963432524924476456790788757411229991905610098937365359268989944351410787958708117338966298055345645424329228062365342630722581237512857045113246485340103698680987114202169601 (-65234142167412114039399/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_16 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3509793529053244252271196185878300889752318574251635059830003130558011802555118710778980299536477176912511780337655787649098652497119849513354723604050105780283780650835971151332966465744369757803168369102281604246169207138646234336386857434841345 (-2040971128627744734363/504882812500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_17 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3505306189762298384797458697137641631600516250126858603748911383453012164574113654309474852842160872171168010573922167378705968646056482716908839989932557410532469678238454432493658635746309246234954934001146404036541170529372637502341247249645825 (-32613786911783039769297/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_18 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510039151616142982075784529270299460427992873850278098349516195085065236619132121379875858447620400660138933632945087096986711137865869725425884281195451436157659886945518291878979559779838477686044530526825493926306770422503948302017756123521152 (-32657823349109742076773/8078125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_19 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3508712294884793519497780939670768574057439511609647918179333129439138180343777354729380805494592149601975465344999483440844210277104335494704330738440639030333108984507081647318442356980975101551938787231626446564416202779959948049048960529809536 (-65290955824924730754219/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_20 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3507260543117485012931464298976481883192283917197375701031138330359092148322776808911478554025356602429211593675299394236912809982063071626954369950512182370540517234307278033712772038354698063376734988760507788283524139858236523298129516312625416 (-6526394047239662125857/1615625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_21 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510035635280406157628804752552249946389615006147530691343155486475554205173389930964695501879732756416157640369036156716492132464669160926739464304569441969955043622921533172048072942351388221062266095305193083633843336220247513900281847867998465 (-65315581555806105232569/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_22 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3509780193024378383721676348126006300912065417942607022880441641443552958404928738726115994055995229726078250443601111217989880335990893025607566810375076223983593871624365774834793725862878742809944629264078389740872503208802101141352986427752712 (-8163853381047516406209/2019531250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_23 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510162327554631527523808264031583985350769431058568435481747800818603965072401991028598797791619666379042246744689310839316893202301609278253433513254495454294492922213266557319134254693339459330434403205803048493114981346647284628498891613634825 (-130635876618827032344051/32312500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_24 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3510056941670273789038321375742098921175498394234787480506899865054230863901909748459089918384366105251648476488233051827249168310437209573880071251880576793697348363544855777789255958905855807554918033767401313944379050157220212382242856879759490 (-65315977250080358037921/16156250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_25 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3508577736437292806603091258048654654500689623144483134542356157183272885179515931288239476496813843800748798902544789118701089697108950914422414056081027448142253630748614527726577402848806984003273270598039764453122066818019549850538769446228098 (-8161056672493099124331/2019531250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_26 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3506673679706597805611611182887412466738342260422348258654584042121083999522332646268438417725440803677804242980080995625374239098043821905103563334188025748902264487369452878655233593585986831725204798995812585481460004732183797747506916835184770 (-4176193315128461049/1034000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560991_27 : ReplayLeaf 178 14 := (decodeReplayLeaf 16 3504124284204070244118783659306365826406144639371849282178254303375006999219393238984851449472293848577165328547502553951538453406228119575172948461029202383669488335260316317021327862860350430098944154860778426056624885709929970357377356323086466 (-32602790692087899225477/8078125000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560991 : ChartTree 178 14 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560991_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560991_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560991_2)))
                (.split 2 false
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560991_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560991_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560991_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560991_6)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560991_7)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560991_8)))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560991_9)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560991_10)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560991_11)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560991_12)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560991_13)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560991_14)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560991_15))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560991_16)
              (.leaf leaf_relativeHlawka320Band0BoxCap560991_17)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560991_18)
              (.leaf leaf_relativeHlawka320Band0BoxCap560991_19))
            (.leaf leaf_relativeHlawka320Band0BoxCap560991_20)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560991_21)
          (.leaf leaf_relativeHlawka320Band0BoxCap560991_22)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560991_23))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560991_24)
          (.leaf leaf_relativeHlawka320Band0BoxCap560991_25))
        (.leaf leaf_relativeHlawka320Band0BoxCap560991_26))
      (.leaf leaf_relativeHlawka320Band0BoxCap560991_27))

private def supportIndex_relativeHlawka320Band0BoxCap560991 {n : ℕ} (start : ℕ) (h : start+n≤178)
    (j : Fin n) : Fin 178 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560991_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560991.support (supportIndex_relativeHlawka320Band0BoxCap560991 0 (by decide) j)).witness).Valid supportGridRelative2069d640n128 (2069/1429:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560991_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560991.support (supportIndex_relativeHlawka320Band0BoxCap560991 64 (by decide) j)).witness).Valid supportGridRelative2069d640n128 (2069/1429:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560991_through178 : ∀ j : Fin 50, ((model_relativeHlawka320Band0BoxCap560991.support (supportIndex_relativeHlawka320Band0BoxCap560991 128 (by decide) j)).witness).Valid supportGridRelative2069d640n128 (2069/1429:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560991 : ∀ j, ((model_relativeHlawka320Band0BoxCap560991.support j).witness).Valid supportGridRelative2069d640n128 (2069/1429:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560991 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560991_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560991 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560991_through128 a
    rwa [hEq] at hValid
  by_cases ht178 : j.val<178
  · let a : Fin 50 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560991 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560991_through178 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560991_0_valid : leaf_relativeHlawka320Band0BoxCap560991_0.Valid model_relativeHlawka320Band0BoxCap560991 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560991_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_1_valid : leaf_relativeHlawka320Band0BoxCap560991_1.Valid model_relativeHlawka320Band0BoxCap560991 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560991_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_2_valid : leaf_relativeHlawka320Band0BoxCap560991_2.Valid model_relativeHlawka320Band0BoxCap560991 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560991_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_3_valid : leaf_relativeHlawka320Band0BoxCap560991_3.Valid model_relativeHlawka320Band0BoxCap560991 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560991_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_4_valid : leaf_relativeHlawka320Band0BoxCap560991_4.Valid model_relativeHlawka320Band0BoxCap560991 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560991_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_5_valid : leaf_relativeHlawka320Band0BoxCap560991_5.Valid model_relativeHlawka320Band0BoxCap560991 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560991_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_6_valid : leaf_relativeHlawka320Band0BoxCap560991_6.Valid model_relativeHlawka320Band0BoxCap560991 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560991_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_7_valid : leaf_relativeHlawka320Band0BoxCap560991_7.Valid model_relativeHlawka320Band0BoxCap560991 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560991_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_8_valid : leaf_relativeHlawka320Band0BoxCap560991_8.Valid model_relativeHlawka320Band0BoxCap560991 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560991_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_9_valid : leaf_relativeHlawka320Band0BoxCap560991_9.Valid model_relativeHlawka320Band0BoxCap560991 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560991_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_10_valid : leaf_relativeHlawka320Band0BoxCap560991_10.Valid model_relativeHlawka320Band0BoxCap560991 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560991_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_11_valid : leaf_relativeHlawka320Band0BoxCap560991_11.Valid model_relativeHlawka320Band0BoxCap560991 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560991_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_12_valid : leaf_relativeHlawka320Band0BoxCap560991_12.Valid model_relativeHlawka320Band0BoxCap560991 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560991_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_13_valid : leaf_relativeHlawka320Band0BoxCap560991_13.Valid model_relativeHlawka320Band0BoxCap560991 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560991_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_14_valid : leaf_relativeHlawka320Band0BoxCap560991_14.Valid model_relativeHlawka320Band0BoxCap560991 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560991_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_15_valid : leaf_relativeHlawka320Band0BoxCap560991_15.Valid model_relativeHlawka320Band0BoxCap560991 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560991_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_16_valid : leaf_relativeHlawka320Band0BoxCap560991_16.Valid model_relativeHlawka320Band0BoxCap560991 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560991_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_17_valid : leaf_relativeHlawka320Band0BoxCap560991_17.Valid model_relativeHlawka320Band0BoxCap560991 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560991_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_18_valid : leaf_relativeHlawka320Band0BoxCap560991_18.Valid model_relativeHlawka320Band0BoxCap560991 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560991_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_19_valid : leaf_relativeHlawka320Band0BoxCap560991_19.Valid model_relativeHlawka320Band0BoxCap560991 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560991_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_20_valid : leaf_relativeHlawka320Band0BoxCap560991_20.Valid model_relativeHlawka320Band0BoxCap560991 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560991_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_21_valid : leaf_relativeHlawka320Band0BoxCap560991_21.Valid model_relativeHlawka320Band0BoxCap560991 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560991_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_22_valid : leaf_relativeHlawka320Band0BoxCap560991_22.Valid model_relativeHlawka320Band0BoxCap560991 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560991_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_23_valid : leaf_relativeHlawka320Band0BoxCap560991_23.Valid model_relativeHlawka320Band0BoxCap560991 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560991_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_24_valid : leaf_relativeHlawka320Band0BoxCap560991_24.Valid model_relativeHlawka320Band0BoxCap560991 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560991_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_25_valid : leaf_relativeHlawka320Band0BoxCap560991_25.Valid model_relativeHlawka320Band0BoxCap560991 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560991_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_26_valid : leaf_relativeHlawka320Band0BoxCap560991_26.Valid model_relativeHlawka320Band0BoxCap560991 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560991_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560991_27_valid : leaf_relativeHlawka320Band0BoxCap560991_27.Valid model_relativeHlawka320Band0BoxCap560991 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560991) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560991_27 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560991 : tree_relativeHlawka320Band0BoxCap560991.Valid model_relativeHlawka320Band0BoxCap560991 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560991_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560991_1_valid,leaf_relativeHlawka320Band0BoxCap560991_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560991_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560991_4_valid,leaf_relativeHlawka320Band0BoxCap560991_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560991_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560991_7_valid,leaf_relativeHlawka320Band0BoxCap560991_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560991_9_valid,⟨leaf_relativeHlawka320Band0BoxCap560991_10_valid,leaf_relativeHlawka320Band0BoxCap560991_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560991_12_valid,⟨leaf_relativeHlawka320Band0BoxCap560991_13_valid,leaf_relativeHlawka320Band0BoxCap560991_14_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560991_15_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560991_16_valid,leaf_relativeHlawka320Band0BoxCap560991_17_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560991_18_valid,leaf_relativeHlawka320Band0BoxCap560991_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560991_20_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560991_21_valid,leaf_relativeHlawka320Band0BoxCap560991_22_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560991_23_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560991_24_valid,leaf_relativeHlawka320Band0BoxCap560991_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560991_26_valid⟩,leaf_relativeHlawka320Band0BoxCap560991_27_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560991 (p : ℝ) (hpa : (517/160 : ℝ)≤p) (hpb : p≤(2069/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (30345317/25850000 : ℝ) (6712233/2937500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560991.orders model_relativeHlawka320Band0BoxCap560991.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560991,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560991.orders model_relativeHlawka320Band0BoxCap560991.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560991.orders model_relativeHlawka320Band0BoxCap560991.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560991.caps j).Valid (517/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560990_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560991_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560991_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560990_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560991.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560991.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560991,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560991.signs i (model_relativeHlawka320Band0BoxCap560991.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560991 p (517/160 : ℝ) (2069/640:ℚ) (2069/1429:ℚ) supportGridRelative2069d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2069d640n128,support_relativeHlawka320Band0BoxCap560991,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560991 valid_relativeHlawka320Band0BoxCap560991
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (517/160 : ℝ)≤p) (hb : p≤(2069/640 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (30345317/25850000 : ℝ) (6712233/2937500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560990 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560991 p ha hb X h he ht

#print axioms solution
