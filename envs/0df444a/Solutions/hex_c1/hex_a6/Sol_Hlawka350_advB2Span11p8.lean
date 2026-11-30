-- Prove2me | solution 1 for Hlawka350.advB2Span11p8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:34:49.302066+00:00
-- url     : https://prove2.me/submissions/c4ae3a8d-98e3-43c7-8e1f-81d4d75cfb92

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB2Span11N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10215844689665, 10215844689668), (10432946153773, 10432946153776), (10651292501080, 10651292501083),
  (10870872129182, 10870872129185), (11091673713336, 11091673713339), (11313686195878, 11313686195881), (11536898776187, 11536898776190),
  (11761300901166, 11761300901169), (11986882256197, 11986882256200), (12213632756554, 12213632756557), (12441542539229, 12441542539232),
  (12670601955163, 12670601955166), (12900801561840, 12900801561843), (13132132116235, 13132132116238), (13364584568090, 13364584568093),
  (13598150053498, 13598150053501), (13832819888778, 13832819888781), (14068585564628, 14068585564631), (14305438740529, 14305438740532),
  (14543371239404, 14543371239407), (14782375042504, 14782375042507), (15022442284503, 15022442284506), (15263565248820, 15263565248823),
  (15505736363116, 15505736363119), (15748948194989, 15748948194992), (15993193447842, 15993193447845), (16238464956915, 16238464956918),
  (16484755685478, 16484755685481), (16732058721175, 16732058721178), (16980367272505, 16980367272508), (17229674665448, 17229674665451),
  (17479974340211, 17479974340214), (17731259848104, 17731259848107), (17983524848528, 17983524848531), (18236763106078, 18236763106081),
  (18490968487748, 18490968487751), (18746134960243, 18746134960246), (19002256587386, 19002256587389), (19259327527610, 19259327527613),
  (19517342031552, 19517342031555), (19776294439718, 19776294439721), (20036179180235, 20036179180238), (20296990766683, 20296990766686),
  (20558723795991, 20558723795994), (20821372946413, 20821372946416), (21084932975566, 21084932975569), (21349398718535, 21349398718538),
  (21614765086042, 21614765086045), (21881027062666, 21881027062669), (22148179705132, 22148179705135), (22416218140642, 22416218140645),
  (22685137565273, 22685137565276), (22954933242409, 22954933242412), (23225600501235, 23225600501238), (23497134735272, 23497134735275),
  (23769531400952, 23769531400955), (24042786016248, 24042786016251), (24316894159331, 24316894159334), (24591851467279, 24591851467282),
  (24867653634816, 24867653634819), (25144296413093, 25144296413096), (25421775608499, 25421775608502), (25700087081514, 25700087081517),
  (25979226745585, 25979226745588)
]

def supportGridAdverse375BLowerB2Span11N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB2Span11N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB2Span11N64 : supportGridAdverse375BLowerB2Span11N64.Valid (73/53:ℚ) (73/53:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_adv350B2Span11_8_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_0_valid : cap_adv350B2Span11_8_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_1_valid : cap_adv350B2Span11_8_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_2_valid : cap_adv350B2Span11_8_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(8148761/100000000:ℚ),(750169/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_3_valid : cap_adv350B2Span11_8_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_3) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(4430399/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_4_valid : cap_adv350B2Span11_8_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_5_valid : cap_adv350B2Span11_8_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_5) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_6_valid : cap_adv350B2Span11_8_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_6) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_7_valid : cap_adv350B2Span11_8_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_7) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_8_valid : cap_adv350B2Span11_8_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_8) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_9_valid : cap_adv350B2Span11_8_9.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_9) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_10_valid : cap_adv350B2Span11_8_10.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_10) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_8_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_8_11_valid : cap_adv350B2Span11_8_11.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_8_11) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_8 : ChartReplay 64 98 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 25567371811844790014341282191702607983482394463853715326670123690154814397650639687802693700082625197211169522544052135479753953790217626771324459948987619096195855887653366347095727204072835057711250740736215091020485220553653182282228449729855615308570835692530791351873628700288502550941914263270317227606475196071426222956900779010241033046006547131749405304462941148318264387152821861162695643380773031876092883036795675298851819796620715449177452784493880888756438493118421830821484712056915100424026071429408250445580620706723489947219998288388913355851456410619654036909060342068169481064494848731689209231446616448011964332621104272795429682457948710868686621874485615822073749014697710934611697462714582128522183350014635930569762775289571189851490755188479103892771939668674220150292590383961681332398399203712221829207728327796783450030708946509200240177373363839757637018846444122266729143743531233534615354823462861676736301974465318177572878888714912615440145004793668196103928517748018124913681752590862798973741844544716339206459953694553651367719725955437880169380617487916507510461713554033510788728700000545617162430117353424797604046153233334523278033285585118806339827409476856941624319138521952744244255910984946210975731841436510642311487598504823896285529234625309058521395857023497134973127385088892248668427170202518666726376837366252192209242430443537750864942211555505993875701552889417425477489887160853888143769656665348448798829330124341914747611874857922710141854458453178305114387076401760502647535011291140824244018453754906810981495080694282734456864157859150073851401178694527172098122733264211238072413592579292068257698018962767313694136272157871403314953009785463062419329201095229461620218526041787925180184906580664166100963610463119835141599978647955207669020991997539783639831059786260769846121703594298886667918815875430780423712325458610253766416793755229466306604114895278730880285511294212215628662877927741162394774512095452123365089000622378176157227415790165818926476653167064869157963916761987592088503947341585502850293781504140563022583144638534438421587461499381057569579183485729263015641136821724231402349577485099079651004940482022428611384976392319946595449088837572536291276931027232511388595140706241279193837932797886570140397914903829624782248332184702311942186239949069919093326477337751308054977314016306544327316082950889918349829527439627286217958391711821282593649135391720850003581414026001633070681529391160306643640871214514363491142557469619992036674802934617468226 j.val
  caps := ![cap_adv350B2Span11_8_0,cap_adv350B2Span11_8_1,cap_adv350B2Span11_8_2,cap_adv350B2Span11_8_3,cap_adv350B2Span11_8_4,cap_adv350B2Span11_8_5,cap_adv350B2Span11_8_6,cap_adv350B2Span11_8_7,cap_adv350B2Span11_8_8,cap_adv350B2Span11_8_9,cap_adv350B2Span11_8_10,cap_adv350B2Span11_8_11]
  extra := asRow 0 0

private def leaf_adv350B2Span11_8_0 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 4224440424308691992321490954336543823250847584554542965388029393084262530882248652126949225313059741305241603542622074843275547925090318416699689658173947243017245142319918257736432699072957422098385822344257731944475959509737462572477077299986562 (-608196481389180153/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_1 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 4215172691701862167389715475615149242916732050003662343175758328856933800605057374214509755450351333613933167416920208484812849875367450915483917458209506040540481278606979863608226265457354939643848114730624263434083245389326977214817850730733696 (-1213724392880157207/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_2 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 4045772358067039252246415879856207655383711761196330219883148518121478150484532107105932372497100578818669147622353381264593833326347467238742502985324972995095423215662397346909212640262706281612970812265640581079151793111695018292200661471084674 (-58247348090103189/12500000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_3 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 4131547716164820568876439366043019440499757672938959802949067358423795738458440304777023813203143997148405318212715242161873492451216105065111789368014302631684066470244136849084793373874134623652337876317680228748693186733654206509976386853544066 (-1189645255297186707/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_4 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3961354539985770292526619379877871917602611950393922121841918596725936690823834149183609366421328069782095153653144947554598653912412105952213548969893030435543534216656967356492583736826771996760089969311446257293007866394222146046785062296224002 (-1140639531438737607/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_5 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 4078004888662296203488878064935443633436545142382322992476713914618090596895273022464508674191427641672818839710119204356030559510546978851975147053300116248003952622420310994151909028399988728725658669401199833897609402030774993782918898622922882 (-1174228060941566439/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_6 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 4174979385375550408940390275525778140385801923235040424441532365288888181240349163681443683044049302787164631875987171959961332674193866162854701807914170627441480508628725226460562559517609117278426227796290672955914884156717793777508183527747713 (-601075535278933641/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_7 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 4195205478764191695245853712683388161271633782161368165766540029060677231072749129203009162666317356621564292232626562186390713923384948110766754872550706212741253978929604804050899184243102396141472137808949152777259196994176210517746781425049729 (-12079749888721971/2500000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_8 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3664203853679775611688941597006351151221725563601633532128903215931322743531712149555110201779865069362574969456721752400971898567909562234208475712589481532739996714767983302618792934585079846548416570531695623561637014991937862430899198763651201 (-597304666242073178001/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_9 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 4219189441083592947771911685031192607607816738241445632826815245863440521013922279336061126997018140157718170293467396035602187571544945238004178838179843567608891274253132001506943559144208255657438330079723245050579645818873525405270051085222151 (-9719047874331987/2000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_10 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 2520290818405174350135468061766763591818568128779542243564098718328770563753122146405749961549934710037107560796732402237836833157097201870760946647233229730963806432292992084279496202722593363164534860891297140059247722177307974024265155691282697 (-1214082024527069571/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_11 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3803139227529613719069828751026869976953078028801650128280939064946473333258240385253156984973695763309548225157783721117257276077977813602742250944293823657396539199662643779744068393358212712668220322153197430456070424601268471190269191335575815 (-608204159919707775849/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_12 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 2307825295884117498529428030155840925361885346810342710115884850288614173268966879275189250644868714276282888362705386620174305286841893093730802861237322661227105978674076999345249407247421399307147264110915096054275716299356334033608538541842695 (-121169596239649945989/25000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_13 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 1719305300160886101043202334560946459179909717570518275187845969494667221566368053442171403092572568659422233329565223775753615208775599413848234616474060887237343552592901975440019522586767730900225397603898868311313180848973979720136814621491465 (-485042519282919985353/100000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_14 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 1709439425821881386236656648662286823586235141336423255707461641436611518033471454632576662887517091925509901540046155638620315071135642711693351327789103808539352829263684987241064621181557522813849596030516400411561213679600269905468233536803081 (-484841189730398131131/100000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_15 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3834866603937718061007455731958914260596253911062285522374670849420879046124472711959300609521527253808098402726098547491459419335799774969465331008891902194463192203206916045482347217598751309886222460474743307386756806448421003710270645263257729 (-148462478736013461/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_16 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3407884727706590078862410586823087853601375112575267325632093491090040487117311700745577300980054920693098800814261436046266766497864652470037750601787803614986122480957545419857702015158033452525329294796608278503556993979297511724273682383253633 (-1196678737398242931/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_8_17 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 2146721508972748918942726313979246068174780591243419855484150575342024502249734221519247396159386021678100557561993943264451644982882342142782524311804507244725847695913457157994393766860844516921526035504143952532627586749161840859519381618966793 (-242932566597704214207/50000000000000000000:ℚ) true)

private def tree_adv350B2Span11_8 : ChartTree 98 12 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.leaf leaf_adv350B2Span11_8_0)
                    (.leaf leaf_adv350B2Span11_8_1))
                  (.leaf leaf_adv350B2Span11_8_2))
                (.leaf leaf_adv350B2Span11_8_3))
              (.leaf leaf_adv350B2Span11_8_4))
            (.leaf leaf_adv350B2Span11_8_5))
          (.leaf leaf_adv350B2Span11_8_6))
        (.split 1 false
          (.leaf leaf_adv350B2Span11_8_7)
          (.leaf leaf_adv350B2Span11_8_8)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350B2Span11_8_9)
          (.leaf leaf_adv350B2Span11_8_10))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_adv350B2Span11_8_11)
            (.leaf leaf_adv350B2Span11_8_12))
          (.split 2 false
            (.leaf leaf_adv350B2Span11_8_13)
            (.leaf leaf_adv350B2Span11_8_14)))))
    (.split 0 false
      (.leaf leaf_adv350B2Span11_8_15)
      (.split 0 true
        (.leaf leaf_adv350B2Span11_8_16)
        (.leaf leaf_adv350B2Span11_8_17)))

private theorem support_adv350B2Span11_8 : ∀ j, ((model_adv350B2Span11_8.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_8_0_valid : leaf_adv350B2Span11_8_0.Valid model_adv350B2Span11_8 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B2Span11_8_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_1_valid : leaf_adv350B2Span11_8_1.Valid model_adv350B2Span11_8 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B2Span11_8_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_2_valid : leaf_adv350B2Span11_8_2.Valid model_adv350B2Span11_8 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_8_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_3_valid : leaf_adv350B2Span11_8_3.Valid model_adv350B2Span11_8 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true) leaf_adv350B2Span11_8_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_4_valid : leaf_adv350B2Span11_8_4.Valid model_adv350B2Span11_8 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv350B2Span11_8_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_5_valid : leaf_adv350B2Span11_8_5.Valid model_adv350B2Span11_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B2Span11_8_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_6_valid : leaf_adv350B2Span11_8_6.Valid model_adv350B2Span11_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_8_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_7_valid : leaf_adv350B2Span11_8_7.Valid model_adv350B2Span11_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_adv350B2Span11_8_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_8_valid : leaf_adv350B2Span11_8_8.Valid model_adv350B2Span11_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_adv350B2Span11_8_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_9_valid : leaf_adv350B2Span11_8_9.Valid model_adv350B2Span11_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350B2Span11_8_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_10_valid : leaf_adv350B2Span11_8_10.Valid model_adv350B2Span11_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv350B2Span11_8_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_11_valid : leaf_adv350B2Span11_8_11.Valid model_adv350B2Span11_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_adv350B2Span11_8_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_12_valid : leaf_adv350B2Span11_8_12.Valid model_adv350B2Span11_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_adv350B2Span11_8_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_13_valid : leaf_adv350B2Span11_8_13.Valid model_adv350B2Span11_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B2Span11_8_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_14_valid : leaf_adv350B2Span11_8_14.Valid model_adv350B2Span11_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B2Span11_8_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_15_valid : leaf_adv350B2Span11_8_15.Valid model_adv350B2Span11_8 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) leaf_adv350B2Span11_8_15 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_16_valid : leaf_adv350B2Span11_8_16.Valid model_adv350B2Span11_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B2Span11_8_16 (by decide +kernel)
private theorem leaf_adv350B2Span11_8_17_valid : leaf_adv350B2Span11_8_17.Valid model_adv350B2Span11_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv350B2Span11_8_17 (by decide +kernel)

private theorem valid_adv350B2Span11_8 : tree_adv350B2Span11_8.Valid model_adv350B2Span11_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_8_0_valid,leaf_adv350B2Span11_8_1_valid⟩,leaf_adv350B2Span11_8_2_valid⟩,leaf_adv350B2Span11_8_3_valid⟩,leaf_adv350B2Span11_8_4_valid⟩,leaf_adv350B2Span11_8_5_valid⟩,leaf_adv350B2Span11_8_6_valid⟩,⟨leaf_adv350B2Span11_8_7_valid,leaf_adv350B2Span11_8_8_valid⟩⟩,⟨⟨leaf_adv350B2Span11_8_9_valid,leaf_adv350B2Span11_8_10_valid⟩,⟨⟨leaf_adv350B2Span11_8_11_valid,leaf_adv350B2Span11_8_12_valid⟩,⟨leaf_adv350B2Span11_8_13_valid,leaf_adv350B2Span11_8_14_valid⟩⟩⟩⟩,⟨leaf_adv350B2Span11_8_15_valid,⟨leaf_adv350B2Span11_8_16_valid,leaf_adv350B2Span11_8_17_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_8 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_8.orders model_adv350B2Span11_8.signs := by
    simpa only [model_adv350B2Span11_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_8.orders model_adv350B2Span11_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_8.orders model_adv350B2Span11_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_8.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_8_0_valid
    · exact cap_adv350B2Span11_8_1_valid
    · exact cap_adv350B2Span11_8_2_valid
    · exact cap_adv350B2Span11_8_3_valid
    · exact cap_adv350B2Span11_8_4_valid
    · exact cap_adv350B2Span11_8_5_valid
    · exact cap_adv350B2Span11_8_6_valid
    · exact cap_adv350B2Span11_8_7_valid
    · exact cap_adv350B2Span11_8_8_valid
    · exact cap_adv350B2Span11_8_9_valid
    · exact cap_adv350B2Span11_8_10_valid
    · exact cap_adv350B2Span11_8_11_valid
  have hExtra : model_adv350B2Span11_8.extra.eval (chartPoint p X)≤model_adv350B2Span11_8.extra.bound := by
    simp only [model_adv350B2Span11_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_8.signs i (model_adv350B2Span11_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_8 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_8 valid_adv350B2Span11_8
private def cap_adv350B2Span11_9_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_9_8_valid : cap_adv350B2Span11_9_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_9_8) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_9 : ChartReplay 64 54 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 53385435666398741235487659322303243750933847146357105231092548099580868207613836449609998526939244456069375357821814557257377466843581854463537163722310088807483994005887716297581255890207822612439680338264996966303738136934218199755681266694424249972490420119273849585668778196973892066521389503264332722584897304875347024639172948239873270074374071652256652751359599833101233669460744899659800934078834282299883862240896026200453938007605901294296973703865276697331902977014043269575865792296248242516105983250368729847603670290969752960326938733918410350448132474974174267637060731061328504354258954269612682839464357881451785037363437354495488946137127219217805600350894354661673599680454407736188202678543439020789756498285094947131329732419634701647896286259375506733241811443438480207314706392825540177361230598494747418718447931525419380549869786895333266340555089969741897072991672397317537810511124595400468289270652461433300654041552952021758130216046704327481765940232381280951264791992307308977478328994345404079358643547613345454395357706470351053004417006759907492576792495271960380782747435390488487835261110670874248805105289521169700100609297237405832304390465725070904182006716774912984004181584426975857480382713167533327642602424150723529899838883038592680111887218384144641168031495995005026240305687143031965642683433234746887483453845486958578086813115117487279549445343111 j.val
  caps := ![cap_adv350B2Span11_8_0,cap_adv350B2Span11_8_1,cap_adv350B2Span11_8_3,cap_adv350B2Span11_8_4,cap_adv350B2Span11_8_2,cap_adv350B2Span11_8_7,cap_adv350B2Span11_8_11,cap_adv350B2Span11_8_10,cap_adv350B2Span11_9_8,cap_adv350B2Span11_8_6,cap_adv350B2Span11_8_8]
  extra := asRow 0 0

private def leaf_adv350B2Span11_9_0 : ReplayLeaf 54 11 := (decodeReplayLeaf 16 4224353479651750963313255534004351876935073818846041079494726217224508469201576239211008255173311378877820696353055560158734028441458550032052287351832099628808925535962206088337565676237809128711716287087163359815954169237060278124147769142169730 (-608183959143337773/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_9_1 : ReplayLeaf 54 11 := (decodeReplayLeaf 16 4212017001777638849316866352928719689735990294411236107274323921121984183971708275888108371547132562446178749847326695932971081045765911116837460455388163884686429064266443944238084364288366592112004066294747515635634260681110455539786625209356416 (-1212815726816610321/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_9_2 : ReplayLeaf 54 11 := (decodeReplayLeaf 16 4056516560979055972802453534885756449798420609248259503599318721520517772381883474164945207129121867767964268192179940633790910455007454450768938462247473073549711556700821922771211424041556624432140620444003281452531602251700593293400330435330178 (-292010163533912073/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_9_3 : ReplayLeaf 54 11 := (decodeReplayLeaf 16 4057591101086141909630450633476883871772601694965807168423490998632520012843059292849751288406985974599819919126934585086654925875375829311446360130005081465961544678247074366534849864771711176125419180419345682765731631507484334566819226698104962 (-292087518716006859/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_9_4 : ReplayLeaf 54 11 := (decodeReplayLeaf 16 4150255429735687230450467433685117939085535216162856541536528327604669309729948975602402069560676044639835849341846020128255793566119856524641634445685105874216274665416826952540365960863805623599579003828893040708890066230494768445457748536983812 (-14937899949998547/3125000000000000:ℚ) true)
private def leaf_adv350B2Span11_9_5 : ReplayLeaf 54 11 := (decodeReplayLeaf 16 4143039413913537007242590273519901041684966448861032672483955280425178162890567882083967153790584899662475488946364944205785687691028655513661798572389701043591616707426562017180017948593993710259109016231323042764023994215889687431269893589258368 (-596477095531656273/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_9_6 : ReplayLeaf 54 11 := (decodeReplayLeaf 16 3903238157849436897439283099297494111141282636839921976716523275772090596649597521103599586297694721755241004363408036633812490411039339870216835274039003633093058877133474815363085521584536882440981833363679454891520256895853010194949990801867013 (-1203641445836010783/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_9_7 : ReplayLeaf 54 11 := (decodeReplayLeaf 16 3764121835967313427596748694022846558148390343197864618428912797329077048605496112759809332357098182830905624871054562878133860932169873513273479443911607444804099716253391551309439079179154358721004249663229219389489246012974634802538821112991874 (-607719256480327011/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_9_8 : ReplayLeaf 54 11 := (decodeReplayLeaf 16 4014264062398759549597467662631875170418537469711209579403006805239921930716565399569623933658969398576016812145619628394280914302258156675589107547213121359431914048868725486430795763281317608251492217612181005054124031134870019995208836807901313 (-1186113931175505261/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_9_9 : ReplayLeaf 54 11 := (decodeReplayLeaf 16 3207669623998371503411229966635961278987696603781875098618158035890023781605845773471682815250616154839180110788081116183625770858158724819117013696535423324088213958334605598716444730911683604004365878173644473499688869919657190199647053476135178 (-1216629535652005731/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_9 : ChartTree 54 11 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.split 1 true
              (.split 0 false
                (.leaf leaf_adv350B2Span11_9_0)
                (.leaf leaf_adv350B2Span11_9_1))
              (.leaf leaf_adv350B2Span11_9_2))
            (.leaf leaf_adv350B2Span11_9_3))
          (.leaf leaf_adv350B2Span11_9_4))
        (.split 1 false
          (.leaf leaf_adv350B2Span11_9_5)
          (.leaf leaf_adv350B2Span11_9_6)))
      (.leaf leaf_adv350B2Span11_9_7))
    (.split 0 false
      (.leaf leaf_adv350B2Span11_9_8)
      (.leaf leaf_adv350B2Span11_9_9))

private theorem support_adv350B2Span11_9 : ∀ j, ((model_adv350B2Span11_9.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_9_0_valid : leaf_adv350B2Span11_9_0.Valid model_adv350B2Span11_9 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_9) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B2Span11_9_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_9_1_valid : leaf_adv350B2Span11_9_1.Valid model_adv350B2Span11_9 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_9) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B2Span11_9_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_9_2_valid : leaf_adv350B2Span11_9_2.Valid model_adv350B2Span11_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_9_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_9_3_valid : leaf_adv350B2Span11_9_3.Valid model_adv350B2Span11_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B2Span11_9_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_9_4_valid : leaf_adv350B2Span11_9_4.Valid model_adv350B2Span11_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B2Span11_9_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_9_5_valid : leaf_adv350B2Span11_9_5.Valid model_adv350B2Span11_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv350B2Span11_9_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_9_6_valid : leaf_adv350B2Span11_9_6.Valid model_adv350B2Span11_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv350B2Span11_9_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_9_7_valid : leaf_adv350B2Span11_9_7.Valid model_adv350B2Span11_9 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_9_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_9_8_valid : leaf_adv350B2Span11_9_8.Valid model_adv350B2Span11_9 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) leaf_adv350B2Span11_9_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_9_9_valid : leaf_adv350B2Span11_9_9.Valid model_adv350B2Span11_9 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) leaf_adv350B2Span11_9_9 (by decide +kernel)

private theorem valid_adv350B2Span11_9 : tree_adv350B2Span11_9.Valid model_adv350B2Span11_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_9_0_valid,leaf_adv350B2Span11_9_1_valid⟩,leaf_adv350B2Span11_9_2_valid⟩,leaf_adv350B2Span11_9_3_valid⟩,leaf_adv350B2Span11_9_4_valid⟩,⟨leaf_adv350B2Span11_9_5_valid,leaf_adv350B2Span11_9_6_valid⟩⟩,leaf_adv350B2Span11_9_7_valid⟩,⟨leaf_adv350B2Span11_9_8_valid,leaf_adv350B2Span11_9_9_valid⟩⟩

theorem middlePrimal_replay_adv350B2Span11_9 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_9.orders model_adv350B2Span11_9.signs := by
    simpa only [model_adv350B2Span11_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_9.orders model_adv350B2Span11_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_9.orders model_adv350B2Span11_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_9.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_8_0_valid
    · exact cap_adv350B2Span11_8_1_valid
    · exact cap_adv350B2Span11_8_3_valid
    · exact cap_adv350B2Span11_8_4_valid
    · exact cap_adv350B2Span11_8_2_valid
    · exact cap_adv350B2Span11_8_7_valid
    · exact cap_adv350B2Span11_8_11_valid
    · exact cap_adv350B2Span11_8_10_valid
    · exact cap_adv350B2Span11_9_8_valid
    · exact cap_adv350B2Span11_8_6_valid
    · exact cap_adv350B2Span11_8_8_valid
  have hExtra : model_adv350B2Span11_9.extra.eval (chartPoint p X)≤model_adv350B2Span11_9.extra.bound := by
    simp only [model_adv350B2Span11_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_9.signs i (model_adv350B2Span11_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_9 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_9 valid_adv350B2Span11_9
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_8 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_9 p ha hb X h

#print axioms solution
