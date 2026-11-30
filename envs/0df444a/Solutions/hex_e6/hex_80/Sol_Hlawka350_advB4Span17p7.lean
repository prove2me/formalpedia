-- Prove2me | solution 1 for Hlawka350.advB4Span17p7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:25:39.975304+00:00
-- url     : https://prove2.me/submissions/fd459aa2-3283-45f3-a9c6-1ab2faa77801

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB4Span17N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerB4Span17N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB4Span17N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB4Span17N64 : supportGridAdverse375BLowerB4Span17N64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (37/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2060337413637/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (279353823597/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12060337413637/10000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12060337413637/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(37/10:ℚ)) ⟨12060337413637, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6728553265811/5000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6728553265811/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(37/10:ℚ)) ⟨6728553265811, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (37/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(134953/100000:ℚ),(1978521/1000000:ℚ),(743101/1000000:ℚ),(2060337413637/10000000000000:ℚ),(279353823597/2000000000000:ℚ)⟩
private def cap_adv350B4Span17_9_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_9_0_valid : cap_adv350B4Span17_9_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_9_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_9_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_9_1_valid : cap_adv350B4Span17_9_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_9_1) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_9_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_9_2_valid : cap_adv350B4Span17_9_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_9_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_9_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_9_3_valid : cap_adv350B4Span17_9_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_9_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_9_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_9_4_valid : cap_adv350B4Span17_9_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_9_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_9 : ChartReplay 64 45 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 1107481673855649274344932591914468372394150240782066543259214537000087961109839992834099419481574689577189753744770525929911480626741388310905690476608126188507476892254156276515060786188386414086150733539295722059356185047463334621207213832268173287253567286239329733733625437283601689735996206201246047811773248716529096112412107748062049601422693065553368193316573419448902421733980514218865328803991443531858780758276237076042367614505780888570419252440922071952235265444056149905720159771741155544342716011247383032159616926979803081410256884941493446463359239605944079367343492534999976002466844350700818763532867081690759906133673012686189589210401736258340380674586289694648671068589447206008197279032665964466583071714619826699912147007144311995697727073377626855848248946304409755832993858022998040863525492969699815211336635036061136096920882557189729698900564854383548268455611068254617580739290050588358491423571614775259935943666597112147888512716266164635432336412394337103833919841932373364735953268148417173046605107349988650024331997805418452898245385540988627286710581115002665441526705573390622651239356498417409552269423019313386798703344569232 j.val
  caps := ![cap_adv350B4Span17_9_0,cap_adv350B4Span17_9_1,cap_adv350B4Span17_9_2,cap_adv350B4Span17_9_3,cap_adv350B4Span17_9_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_9_0 : ReplayLeaf 45 5 := (decodeReplayLeaf 16 4425444307239844894554135265706472539691649558676393125424831497569885893192357200379265307511190570225740966813993119748333041456468432340043429610493380166212123594604234104038818539967422383163579593732705551113953618291000035120895637486366850 (-39820950019113939/7812500000000000:ℚ) true)
private def leaf_adv350B4Span17_9_1 : ReplayLeaf 45 5 := (decodeReplayLeaf 16 4335860236601251145787255393966542231380187610743488157557565402271463217905421455139303004856784211860273205429590230161338960963361424519290383860315625610022200409703459904183815383196576578125793783180791307019810451563969133054741045135442176 (-499390144643284293/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_9_2 : ReplayLeaf 45 5 := (decodeReplayLeaf 16 4329603268792453783226698650273066006746313457592493163376707089969510641465763232726560626684350475220499058678568323370719637318332210663671152612071873852387327241147669897671747631416062955197930232823026163626477036846871862299305662104060032 (-498669492023837343/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_9_3 : ReplayLeaf 45 5 := (decodeReplayLeaf 16 4069117180784277188285253855240124432471782850127708970242524069120331915397390716622927211383480343026622976294125372777068420941800375208642991055283472253486379362146159621841260847871417547683021804153050815471931441680757775891718402365096193 (-1255620012088473/250000000000000:ℚ) true)
private def leaf_adv350B4Span17_9_4 : ReplayLeaf 45 5 := (decodeReplayLeaf 16 3965682419962816973698313934629385379039889309236539514274983749978971053694689356807865082799985986634408708796782249483684676976939638815103551033651887253695007240380573682847965397140402172414568034923551393773511560180673686308079092963725442 (-1269064040545136859/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_9_5 : ReplayLeaf 45 5 := (decodeReplayLeaf 16 3980183215505957604093282056702287516919477561048338017471076370984630150471187278261120092368596334739215460524446818258356550687417837979256021708285066600113091109114155861281480972080418957809092005062700167551174836881721990324467655935951108 (-2530885446983223267/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_9_6 : ReplayLeaf 45 5 := (decodeReplayLeaf 16 3345476358264649407941119474406173692392222480196995213130808629559186556142863121079561379374800564925020287428446575129072733102789441744498848899497400697244381817346203996230836543714674760263489323459954012385998911267575849130269791989432579 (-2491558769477067849/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_9 : ChartTree 45 5 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350B4Span17_9_0)
          (.leaf leaf_adv350B4Span17_9_1))
        (.split 1 false
          (.leaf leaf_adv350B4Span17_9_2)
          (.leaf leaf_adv350B4Span17_9_3)))
      (.leaf leaf_adv350B4Span17_9_4))
    (.split 0 true
      (.leaf leaf_adv350B4Span17_9_5)
      (.leaf leaf_adv350B4Span17_9_6))

private theorem support_adv350B4Span17_9 : ∀ j, ((model_adv350B4Span17_9.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_9_0_valid : leaf_adv350B4Span17_9_0.Valid model_adv350B4Span17_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv350B4Span17_9_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_9_1_valid : leaf_adv350B4Span17_9_1.Valid model_adv350B4Span17_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B4Span17_9_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_9_2_valid : leaf_adv350B4Span17_9_2.Valid model_adv350B4Span17_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv350B4Span17_9_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_9_3_valid : leaf_adv350B4Span17_9_3.Valid model_adv350B4Span17_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv350B4Span17_9_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_9_4_valid : leaf_adv350B4Span17_9_4.Valid model_adv350B4Span17_9 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv350B4Span17_9_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_9_5_valid : leaf_adv350B4Span17_9_5.Valid model_adv350B4Span17_9 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false) leaf_adv350B4Span17_9_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_9_6_valid : leaf_adv350B4Span17_9_6.Valid model_adv350B4Span17_9 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv350B4Span17_9_6 (by decide +kernel)

private theorem valid_adv350B4Span17_9 : tree_adv350B4Span17_9.Valid model_adv350B4Span17_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_9_0_valid,leaf_adv350B4Span17_9_1_valid⟩,⟨leaf_adv350B4Span17_9_2_valid,leaf_adv350B4Span17_9_3_valid⟩⟩,leaf_adv350B4Span17_9_4_valid⟩,⟨leaf_adv350B4Span17_9_5_valid,leaf_adv350B4Span17_9_6_valid⟩⟩

theorem middlePrimal_replay_adv350B4Span17_9 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_9.orders model_adv350B4Span17_9.signs := by
    simpa only [model_adv350B4Span17_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_9.orders model_adv350B4Span17_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_9.orders model_adv350B4Span17_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_9.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_9_0_valid
    · exact cap_adv350B4Span17_9_1_valid
    · exact cap_adv350B4Span17_9_2_valid
    · exact cap_adv350B4Span17_9_3_valid
    · exact cap_adv350B4Span17_9_4_valid
  have hExtra : model_adv350B4Span17_9.extra.eval (chartPoint p X)≤model_adv350B4Span17_9.extra.bound := by
    simp only [model_adv350B4Span17_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_9.signs i (model_adv350B4Span17_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_9 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_9 valid_adv350B4Span17_9
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_9 p ha hb X h

#print axioms solution
