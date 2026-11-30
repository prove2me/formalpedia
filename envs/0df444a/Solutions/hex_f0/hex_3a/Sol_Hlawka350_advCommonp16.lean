-- Prove2me | solution 1 for Hlawka350.advCommonp16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:31:22.204146+00:00
-- url     : https://prove2.me/submissions/d41c96da-affc-4500-863a-f5496e070209

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350Common_37_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_37_0_valid : cap_adv350Common_37_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_37_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_37_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_37_1_valid : cap_adv350Common_37_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_37_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_37_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_37_2_valid : cap_adv350Common_37_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_37_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_37_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_37_3_valid : cap_adv350Common_37_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_37_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_37_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_37_4_valid : cap_adv350Common_37_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_37_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_37_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_37_5_valid : cap_adv350Common_37_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_37_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_37_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_37_6_valid : cap_adv350Common_37_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_37_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_37_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_37_7_valid : cap_adv350Common_37_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_37_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_37_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_37_8_valid : cap_adv350Common_37_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_37_8) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_37_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_37_9_valid : cap_adv350Common_37_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_37_9) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_37 : ChartReplay 64 97 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 963668490912878022795732531817657492989140082459452873192947948113612652255176100429308341176263563760829685276536857359777704319792241234251060346420136921830509443504302340515048619268388036552401478289185014787245701676961687918492551620594616734431585994555638851653404161303003830714435638560798729510835549104115629997321614906316869365368054245752127691147225414955870473629586278903960533287570622653784390665466379542889372766524243138951445804644043929765433695167395272298804592409147742633160461989880262887364688404197373154535724494816467999352496120028681220374397154711903209442247728144484316917084046286852090191471087812978119350641078026216428490726676642000083123264178050845028434711192663873557961718115001160108019635687773033539149839572407593802237966814036832950221168749223730934011032677051515573632043652750398216217434220100042063187069814671136904766285560105384848172065828713716005668195580240949845374346022163762160968961364713971588089822994910328558296820322584146707224875305708900179315398185013766197725424912132532957315664891082541250125350944007499430387658988276148803226295005897077630953351759147987467827428995993736694980895471643415067937312576815210847272322701212578007960379478771292352881955318840358312407662422767656362528642999432684807526140687827716103926213277900850335819540451382634811133109226883382040103473231546256336846261252140369837785949921002870272738629246453289587253780999409477011231637248219047679712031840254731757506191857495058523060076392719850920806426692469464615840864456285950238689926538411772300987571962311171654622056369989522300822398329568982461884506679634346066985567174997634601082475952316573204530670775852802052731533795027708452492178969957798325443183970331030384765467914994406399135751274334621914468243364685046562072920383000694785968032318285379921854171440074931583912905855376858963977713774650554564245617936780037936454937266972541776080097968774259205089007805468113487025235758296625440671954353318752568323835738290532380767662337023196760950007954653244674574510047222961428676388330268513701655725828317006739172537106389673407772009804488036133684183574325166603983330297664499755320193110605051165735765824098570709464722403042884578674200979683304824433220688617974151173435412034399505541255793604647550659505544224576365643448015768783630877287438531869695719424449083284935255247000858051089080411928912597237762573065959091942440629111717275524343820078264872727019682435723826640617381549155 j.val
  caps := ![cap_adv350Common_37_0,cap_adv350Common_37_1,cap_adv350Common_37_2,cap_adv350Common_37_3,cap_adv350Common_37_4,cap_adv350Common_37_5,cap_adv350Common_37_6,cap_adv350Common_37_7,cap_adv350Common_37_8,cap_adv350Common_37_9]
  extra := asRow 0 0

private def leaf_adv350Common_37_0 : ReplayLeaf 97 10 := (decodeReplayLeaf 11 400407548967668251756403546246649530629004360216765782128018866951048914847468660136558285234343771680377342259537830057984946963314306011968889621239443967526757826816 (-1124430354257323948221/250000000000000000000:ℚ) true)
private def leaf_adv350Common_37_1 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 797933365590874440353115914796554192934981379592064675455785599425755362986505478456998004171941685777758656223958330813169570423099701895066398546443505683789644635589029531064015534072565426220873592586432723104156324699102447885191549453172992 (-2227809708889624402371/500000000000000000000:ℚ) true)
private def leaf_adv350Common_37_2 : ReplayLeaf 97 10 := (decodeReplayLeaf 15 574986816866859284659859239857850767545911973355822690984897381464322162435692002809640280665577197731198924504197402464069451365803907303548909219445756477946193966037358070502382446856208241609661580713028807760051247422182383745 (-28775056340337536181/6250000000000000000:ℚ) true)
private def leaf_adv350Common_37_3 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 2070113029763499889305648874642674285693809326140932791518621769515677789208039957180893598768265076161663750583740492893670227853191355747256520120660559905108936045742798618939641997999477708567369874714725195339432413378179452032965073186160896 (-1154404909956744471/250000000000000000:ℚ) true)
private def leaf_adv350Common_37_4 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 1821939873203468809335721873008215775456001593411651759899945140934034780987070017889711011152853745274371131118938881516435416265084202720989267892193354440375961058822523739941196082532274974870358618980080887115389445619032760995809040863506688 (-1146680076677623883553/250000000000000000000:ℚ) true)
private def leaf_adv350Common_37_5 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 2336600382855131722042474270162480090879563977610662064342543534917912836444789874306355517233409712181285456211086190667644573613010932272657180600914901799533371012624166516128769142469705821853848701396731268653665946772682920826984234900095232 (-462119857663714064241/100000000000000000000:ℚ) true)
private def leaf_adv350Common_37_6 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 496971127628547745771747396275918642915794017518827041424754198375761838359752005444470623325149163402215458144840554926223603606778303834587830346941719258369376937434428627432999862847286693849121941459657667120305394655092001459836108532605057 (-570764892534250881/125000000000000000:ℚ) true)
private def leaf_adv350Common_37_7 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 1449541477524229587512614361519041861415574761085375687612890209264770400744910153231048352927676860633272339986479299465749374248302916240330617551736681025873788813779691583973199973031475769444589924250466855991696908738104911898614650896298113 (-71587530176841243/15625000000000000:ℚ) true)
private def leaf_adv350Common_37_8 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 2058732031473143058699922054932153280625360076710776030289975372404271008964910583643035627067660574442160010491758609163420080849337305164381022885725487779457831700898310639795773778131723662404279576662152389279654970911910959811223626337517698 (-230817716048393409507/50000000000000000000:ℚ) true)
private def leaf_adv350Common_37_9 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 1736719757541881514710329876442075172965163170981969472419233649381739884115905276942671229396239566088274115235955953481358511077157929913716547064962848912600150920967804877024686926306823325145329242256357746442489275390937941674528541047177346 (-143340323303029590759/31250000000000000000:ℚ) true)
private def leaf_adv350Common_37_10 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 2603274205928501482437290170302438316201203277343436717134564318771421780845176761744800064521409707773907686815151622683137412026838987668766819316337591818776184319634853580162081812849181804265673095582329648743828286596232396573447324764832006 (-231475340887278182049/50000000000000000000:ℚ) true)
private def leaf_adv350Common_37_11 : ReplayLeaf 97 10 := (decodeReplayLeaf 11 866357548357085162706624715828906733277748255698640766060531309321527832771632169260540794138703073098476902680812496121490239469058528257233770092402520819042545139972 (-1154655747580823528571/250000000000000000000:ℚ) true)
private def leaf_adv350Common_37_12 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 642110802391935168610449684303287099087099795847960038644056598078340982175949684060206935769870166646913320950683693327946098872848215195367730571055536062275877347458889150452764677485283203234441009964740167052672365254789211866286017055703303 (-72212937024134628921/15625000000000000000:ℚ) true)
private def leaf_adv350Common_37_13 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 2422820127649161097510007206537910558468042995889776684354385431099412115155525196902365009193468448689583132595744405862440780947078822888799111579259900061523534828398240516261606346859368319866866660061424480708210805672053403600089897875112200 (-1158979708970886771681/250000000000000000000:ℚ) true)
private def leaf_adv350Common_37_14 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 2110729051739151686085249770591449581771909699143783230646465657183423658533615810746381594811446829232324613977831418805568779391439928536716240852632295897368649136444929776184746930570748912142073521577157116538424193898850784403341632666173702 (-578673884381253517047/125000000000000000000:ℚ) true)
private def leaf_adv350Common_37_15 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 133904305584947181591606320214069397706586783183176583145709481766460594953435947458017879698748209274636682967993520764412930020524080181285861728711978454201401251752997655501183621067988899167541011876307990310213507746490538259567752928813318 (-1135231140874886669949/250000000000000000000:ℚ) true)
private def leaf_adv350Common_37_16 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 607676316311808059097751188259001263177635744643811795547398895924842515331636537333664649651671557534347622222526987079480990626326863917389329530421090140192506293898512751586247708949760085436654658045448920746736810954773160581537590680846596 (-285692381561946556167/62500000000000000000:ℚ) true)
private def leaf_adv350Common_37_17 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 1440321358707959610443069279202475452629427990730861566549357378393195333298844111510189540124690520184284417141065907308449721022916330436263317303426232904052213265375525211331946849579919928668599271251000224442054876958612293955974210574713094 (-573196090808224762533/125000000000000000000:ℚ) true)
private def leaf_adv350Common_37_18 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 689242907049736327124945892620161983026034278900551649523846533567116145092464066889425608334026047883463733033193578671569357966061930406023388930123745440244247604965850649647591392854559103639681803278855597236769356908809068626346842847416580 (-1155336811626674276193/250000000000000000000:ℚ) true)
private def leaf_adv350Common_37_19 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 1857447701231839218838571009915699561698221317887074373078683004645955775814444392672740724702249083650090868092605021691346075804343141951954683881721802541893333409692597231233698209147147203398613884914166396292386313112865336978787704684368132 (-579547673473310179461/125000000000000000000:ℚ) true)
private def leaf_adv350Common_37_20 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 1559887505070712547543487265385266663963130420739146812693147454649488844766367823014233382967840477412294480722706045573837759017421134127440816460135304157192151647699044261031789227473532769588560243883851491247367825023972978274922513587863812 (-11568846284447823423/2500000000000000000:ℚ) true)
private def leaf_adv350Common_37_21 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 142575954167181781596550397548865995070627625856918639425126173627040757429013716698600226580171084537942933271846633792764501594921827929371280206254927922160710911797427070251770149734307050416578215592201534340840375519241435928232699118616706 (-2271757357100356008981/500000000000000000000:ℚ) true)
private def leaf_adv350Common_37_22 : ReplayLeaf 97 10 := (decodeReplayLeaf 11 1002213821140501424329686811961765449028767120001487278526107930385490508253471141825841660767233332979887480341830025184603156888691856032181844534016463718040126718214 (-2319120554254110134817/500000000000000000000:ℚ) true)

private def tree_adv350Common_37 : ChartTree 97 10 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_37_0)
          (.leaf leaf_adv350Common_37_1))
        (.leaf leaf_adv350Common_37_2))
      (.split 0 true
        (.split 1 true
          (.split 2 false
            (.leaf leaf_adv350Common_37_3)
            (.leaf leaf_adv350Common_37_4))
          (.leaf leaf_adv350Common_37_5))
        (.split 1 true
          (.leaf leaf_adv350Common_37_6)
          (.leaf leaf_adv350Common_37_7))))
    (.split 1 true
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.leaf leaf_adv350Common_37_8)
            (.leaf leaf_adv350Common_37_9))
          (.leaf leaf_adv350Common_37_10))
        (.split 0 true
          (.leaf leaf_adv350Common_37_11)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_37_12)
                (.leaf leaf_adv350Common_37_13))
              (.leaf leaf_adv350Common_37_14))
            (.leaf leaf_adv350Common_37_15))))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350Common_37_16)
          (.leaf leaf_adv350Common_37_17))
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv350Common_37_18)
                (.leaf leaf_adv350Common_37_19))
              (.leaf leaf_adv350Common_37_20))
            (.leaf leaf_adv350Common_37_21))
          (.leaf leaf_adv350Common_37_22))))

private theorem support_adv350Common_37 : ∀ j, ((model_adv350Common_37.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_37_0_valid : leaf_adv350Common_37_0.Valid model_adv350Common_37 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_37_0 (by decide +kernel)
private theorem leaf_adv350Common_37_1_valid : leaf_adv350Common_37_1.Valid model_adv350Common_37 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_37_1 (by decide +kernel)
private theorem leaf_adv350Common_37_2_valid : leaf_adv350Common_37_2.Valid model_adv350Common_37 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_37_2 (by decide +kernel)
private theorem leaf_adv350Common_37_3_valid : leaf_adv350Common_37_3.Valid model_adv350Common_37 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_adv350Common_37_3 (by decide +kernel)
private theorem leaf_adv350Common_37_4_valid : leaf_adv350Common_37_4.Valid model_adv350Common_37 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_adv350Common_37_4 (by decide +kernel)
private theorem leaf_adv350Common_37_5_valid : leaf_adv350Common_37_5.Valid model_adv350Common_37 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv350Common_37_5 (by decide +kernel)
private theorem leaf_adv350Common_37_6_valid : leaf_adv350Common_37_6.Valid model_adv350Common_37 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv350Common_37_6 (by decide +kernel)
private theorem leaf_adv350Common_37_7_valid : leaf_adv350Common_37_7.Valid model_adv350Common_37 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_37_7 (by decide +kernel)
private theorem leaf_adv350Common_37_8_valid : leaf_adv350Common_37_8.Valid model_adv350Common_37 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_adv350Common_37_8 (by decide +kernel)
private theorem leaf_adv350Common_37_9_valid : leaf_adv350Common_37_9.Valid model_adv350Common_37 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv350Common_37_9 (by decide +kernel)
private theorem leaf_adv350Common_37_10_valid : leaf_adv350Common_37_10.Valid model_adv350Common_37 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_37_10 (by decide +kernel)
private theorem leaf_adv350Common_37_11_valid : leaf_adv350Common_37_11.Valid model_adv350Common_37 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true).bisect 0 true false) leaf_adv350Common_37_11 (by decide +kernel)
private theorem leaf_adv350Common_37_12_valid : leaf_adv350Common_37_12.Valid model_adv350Common_37 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_37_12 (by decide +kernel)
private theorem leaf_adv350Common_37_13_valid : leaf_adv350Common_37_13.Valid model_adv350Common_37 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_37_13 (by decide +kernel)
private theorem leaf_adv350Common_37_14_valid : leaf_adv350Common_37_14.Valid model_adv350Common_37 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_37_14 (by decide +kernel)
private theorem leaf_adv350Common_37_15_valid : leaf_adv350Common_37_15.Valid model_adv350Common_37 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true true) leaf_adv350Common_37_15 (by decide +kernel)
private theorem leaf_adv350Common_37_16_valid : leaf_adv350Common_37_16.Valid model_adv350Common_37 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true false) leaf_adv350Common_37_16 (by decide +kernel)
private theorem leaf_adv350Common_37_17_valid : leaf_adv350Common_37_17.Valid model_adv350Common_37 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true true) leaf_adv350Common_37_17 (by decide +kernel)
private theorem leaf_adv350Common_37_18_valid : leaf_adv350Common_37_18.Valid model_adv350Common_37 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350Common_37_18 (by decide +kernel)
private theorem leaf_adv350Common_37_19_valid : leaf_adv350Common_37_19.Valid model_adv350Common_37 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350Common_37_19 (by decide +kernel)
private theorem leaf_adv350Common_37_20_valid : leaf_adv350Common_37_20.Valid model_adv350Common_37 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_37_20 (by decide +kernel)
private theorem leaf_adv350Common_37_21_valid : leaf_adv350Common_37_21.Valid model_adv350Common_37 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_adv350Common_37_21 (by decide +kernel)
private theorem leaf_adv350Common_37_22_valid : leaf_adv350Common_37_22.Valid model_adv350Common_37 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_37) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_adv350Common_37_22 (by decide +kernel)

private theorem valid_adv350Common_37 : tree_adv350Common_37.Valid model_adv350Common_37 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_37_0_valid,leaf_adv350Common_37_1_valid⟩,leaf_adv350Common_37_2_valid⟩,⟨⟨⟨leaf_adv350Common_37_3_valid,leaf_adv350Common_37_4_valid⟩,leaf_adv350Common_37_5_valid⟩,⟨leaf_adv350Common_37_6_valid,leaf_adv350Common_37_7_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350Common_37_8_valid,leaf_adv350Common_37_9_valid⟩,leaf_adv350Common_37_10_valid⟩,⟨leaf_adv350Common_37_11_valid,⟨⟨⟨leaf_adv350Common_37_12_valid,leaf_adv350Common_37_13_valid⟩,leaf_adv350Common_37_14_valid⟩,leaf_adv350Common_37_15_valid⟩⟩⟩,⟨⟨leaf_adv350Common_37_16_valid,leaf_adv350Common_37_17_valid⟩,⟨⟨⟨⟨leaf_adv350Common_37_18_valid,leaf_adv350Common_37_19_valid⟩,leaf_adv350Common_37_20_valid⟩,leaf_adv350Common_37_21_valid⟩,leaf_adv350Common_37_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_37 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_37.orders model_adv350Common_37.signs := by
    simpa only [model_adv350Common_37,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_37.orders model_adv350Common_37.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_37.orders model_adv350Common_37.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_37.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_37_0_valid
    · exact cap_adv350Common_37_1_valid
    · exact cap_adv350Common_37_2_valid
    · exact cap_adv350Common_37_3_valid
    · exact cap_adv350Common_37_4_valid
    · exact cap_adv350Common_37_5_valid
    · exact cap_adv350Common_37_6_valid
    · exact cap_adv350Common_37_7_valid
    · exact cap_adv350Common_37_8_valid
    · exact cap_adv350Common_37_9_valid
  have hExtra : model_adv350Common_37.extra.eval (chartPoint p X)≤model_adv350Common_37.extra.bound := by
    simp only [model_adv350Common_37,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_37.signs i (model_adv350Common_37.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_37 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_37,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_37 valid_adv350Common_37
private def model_adv350Common_38 : ChartReplay 64 86 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1427468795300467067399281859788365424014910904607651978901778429628684108949138951524911523980434775710099927440763867574574627314593499721675821135151828464021915404707737684191139948329341618381908803112781154879744218946075427715992286310458484286983612144180251438118219609526355449880494494751002872775495527053921944486782492939070006826775341194205994714978050496879587979211171623545366985639308404424985679784111838121825463454405969874217096366583581159876773094925550110978814910572960423655158582296655452684786876793968354443431983601026475610634591480589943590684328358533170922387227973054554984593300979424281891301669353607713818570765593065659660704035360666202969231513933208233711504773885084977140822233528172166610959770975003092643012280591391396054926455709066365943192353150120470990286699387441992542558094893381317401310940478743580794700393483931864378389406316807242450214713394754798332544618796720209056326828417667203465708937385016848928181712236732493300985564965008884834289285871633079539761631451603668106426719643733652211916801876432130242161684896283470671789405321438497156069297916118232611146262288535004361420305218405037974000096265758111859640873111925591417422533605306780075574257771864874456031316871596881756605308672574166487748567069713649052115601376584333758888460276864653321184233306794699284530743097948983467028884753965832491056659271794616314849600429580707961133130121238626216151589103123444043942716554625185094339790291851616369327135044878799473921500382544802558825014490903256803115176671766563180063621245386525193829158612207742039291540203168996638522003775572779163115689295920764394445498603765327329168306964780873834863495099494722473019512890745463222748962998839430196557305662451017901469403516813257791255337306208698716007511646976552797250204856101117884291065699358887143373690484589597766898702238244814581490505528699263626635080553093016909931200660699832515627456503247816428685865354906708492131657029950315469912916828059520346142449690131912891854848612213138920480624900459552637683058735985561589051523802191672179123746863115167677918010574352222583870495615846181093465257417840034269446957806466528005169316510360068039420532855894363 j.val
  caps := ![cap_adv350Common_37_0,cap_adv350Common_37_2,cap_adv350Common_37_1,cap_adv350Common_37_4,cap_adv350Common_37_6,cap_adv350Common_37_7,cap_adv350Common_37_8,cap_adv350Common_37_9]
  extra := asRow 0 0

private def leaf_adv350Common_38_0 : ReplayLeaf 86 8 := (decodeReplayLeaf 12 2472145527076036923788651902257224018045411144975263885091584828408360075969361596015458067366122955699386455516884645068503182515618331866934319742514415362880994273604686239111414016 (-1119705595032202767537/250000000000000000000:ℚ) true)
private def leaf_adv350Common_38_1 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 601776556119936119972465922913477580356099722273195363804146999537590411772002567338672526452456705254902794538312175485408743677501453295444246740763135780421125390023629515238607174853574295093071164194452988598305603801371247139223683094688000 (-1111347803771641708947/250000000000000000000:ℚ) true)
private def leaf_adv350Common_38_2 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1715543133486447438785026206027173636720186866009446186227936315879185333450622923615565054739250159137022706070523918527187325498139042566605737458636120872078984920157849540578159459768299793445543494549544200857078801171430720784779932251291907 (-2315371683727320488547/500000000000000000000:ℚ) true)
private def leaf_adv350Common_38_3 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 503563632007361589745107721700143613067837713875645518375495390122292373034063522683198141074423191964710818063995360697595114329868575334474995039844071972850538856903830242355057162328938734780118873126711235234090179702307541600086656573079811 (-570781966601330383803/125000000000000000000:ℚ) true)
private def leaf_adv350Common_38_4 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1886343229213547156881661751128213470865302276298259700756420802490909564396074895330562282807164699906794838861708275009039762399391824720584093127525607185768955664533413581054780839127103580924557941746468234393316580123530406573080424379154688 (-578748095302787964507/125000000000000000000:ℚ) true)
private def leaf_adv350Common_38_5 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2726932924290229419125178396812631242149047333407037405407698387727638565284326073787065141294362093456385796139467265725906516224035651833352559670564553880905235988456975741002220193334886536192339824057783095539241261475527935329603372076863617 (-453516419989335417027/100000000000000000000:ℚ) true)
private def leaf_adv350Common_38_6 : ReplayLeaf 86 8 := (decodeReplayLeaf 13 4529488683280715486220800277131241376589536097858937975805763364331544180391392467177660337880560866144751142373723177570127890543945916210070372252860741842285667205065409151332477133527960310087939 (-2312996515904461872573/500000000000000000000:ℚ) true)
private def leaf_adv350Common_38_7 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 659435345765812185350661277483116542301835091360553877492967769260035664834277028051457336288938154048021784150452551167940062679325288033622115652714457922559414993919834160867899821022650743582756136614565827099069628426810280319140707793428739 (-115247218592537760357/25000000000000000000:ℚ) true)
private def leaf_adv350Common_38_8 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2220327558402004929042931280019640540784996884863698896147417933424692051986500619548350270468928967843005682988366797123833188355699359724873276765723354656714472091774340566626687021781470553924342075950229465280585770235548389525246292238131459 (-23089021836348151053/5000000000000000000:ℚ) true)
private def leaf_adv350Common_38_9 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1712466079248056181640490696170671113943412232191042382289959449682896651002755231238790812460015131879873179509654810314360770638566518720454160600747402135813392974567694292701635757043243623824647636577034204542712764597342836956600449795313923 (-2317422770603886616389/500000000000000000000:ℚ) true)
private def leaf_adv350Common_38_10 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1715480881320453054659640355442778438004374540343509664412988592822535367644112677760603275471705651394044200769645876286338868779563995855377061360038599496268622412973411153936873537292610996750141009055333107354941470110256599139391485131796609 (-448618403158548111/100000000000000000:ℚ) true)
private def leaf_adv350Common_38_11 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 718779892810501488470441995080141196935910113553072287335391971781775385382777165999102703257708091350514687073905807446171198748884533150730682854055943285543678396268704540181708687081482840255385255512375723854317855175370758254699846896935041 (-222371141969041848147/50000000000000000000:ℚ) true)
private def leaf_adv350Common_38_12 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 539965807471541293215269571553442974753241930977822251946524449338286456865164816131073678852357660381250494318135790637449382653451204441389783338428482508373775563945196557466415814833645362488025510685029333958184408349784784896588760185061505 (-2285615319513782814681/500000000000000000000:ℚ) true)
private def leaf_adv350Common_38_13 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2596997129888680384916961398789118435742179253538784871230760265817191411663975481738499636871580752157018889095349281928671781539258525907374343831392663811023221077557805327939988926088468012118740000485007018799452605324107109159157778709840132 (-113324681217911911767/25000000000000000000:ℚ) true)
private def leaf_adv350Common_38_14 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 646593218812850586639029520479421966103354936819988254902730825510291619716755774496816614932525151236736684267057062647667832264724713061274565648825360651450629359607079244425711670825174762338257776924832129928857725632257477411895104892182789 (-144074666450319560043/31250000000000000000:ℚ) true)
private def leaf_adv350Common_38_15 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1298274678904967239789214881703955189428355198190856946560445393579909161909669371060910468777639518207123295425090083018771798203614470265834905052328463324613119832348283136717419447195748408951268411069872221280409137031002087709076212206612609 (-115643897190192666291/25000000000000000000:ℚ) true)
private def leaf_adv350Common_38_16 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1601070125944639273480992146256054813275367255583592150068003339540609763813582526271533852362284354998819925852165681676910360017272793672284831146702340205137110664199322111584548332576827057093213813145970166056470249788398965594120339091517700 (-2318877517777357708857/500000000000000000000:ℚ) true)
private def leaf_adv350Common_38_17 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1372614444344222490946703721244183799809180172701967803100117104227074784886234645906884811942655311148121759161786743871269360693626439632969243500142005111429279810034555077207907055430262299960092824931422570898694465338424790607602480722313476 (-561085397522358968229/125000000000000000000:ℚ) true)
private def leaf_adv350Common_38_18 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 387380382951246089308536697528824487680737344332437896342043105129294543697615014352623526957631518398966875678138828815458527116491539048638633713906338135557768946326571359488123587122599180880523552235598457889930358594396904899156606553522439 (-71322119096561898039/15625000000000000000:ℚ) true)
private def leaf_adv350Common_38_19 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2165977901153101548655485122528078395440354540410069133787971811873926328015854348282937557895340898499527041738422500232334678127519765011412096592205197248837943129217220788759230898226674799253581436046307012458019396577350051402108415123964033 (-449748879844146062007/100000000000000000000:ℚ) true)
private def leaf_adv350Common_38_20 : ReplayLeaf 86 8 := (decodeReplayLeaf 12 10762377940512008160017246644574529988251718688842109122263636828977859800705965927893041935679484467693992903572829530358084387009615968823050173946148073728060296851458918945453224196 (-1154022503590524893661/250000000000000000000:ℚ) true)

private def tree_adv350Common_38 : ChartTree 86 8 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_38_0)
          (.leaf leaf_adv350Common_38_1))
        (.split 1 true
          (.leaf leaf_adv350Common_38_2)
          (.leaf leaf_adv350Common_38_3)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_38_4)
          (.leaf leaf_adv350Common_38_5))
        (.split 1 true
          (.leaf leaf_adv350Common_38_6)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv350Common_38_7)
                (.leaf leaf_adv350Common_38_8))
              (.leaf leaf_adv350Common_38_9))
            (.leaf leaf_adv350Common_38_10)))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_38_11)
          (.leaf leaf_adv350Common_38_12))
        (.split 1 false
          (.leaf leaf_adv350Common_38_13)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_38_14)
                (.leaf leaf_adv350Common_38_15))
              (.leaf leaf_adv350Common_38_16))
            (.leaf leaf_adv350Common_38_17))))
      (.split 1 false
        (.leaf leaf_adv350Common_38_18)
        (.split 0 false
          (.leaf leaf_adv350Common_38_19)
          (.leaf leaf_adv350Common_38_20))))

private theorem support_adv350Common_38 : ∀ j, ((model_adv350Common_38.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_38_0_valid : leaf_adv350Common_38_0.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_38_0 (by decide +kernel)
private theorem leaf_adv350Common_38_1_valid : leaf_adv350Common_38_1.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_38_1 (by decide +kernel)
private theorem leaf_adv350Common_38_2_valid : leaf_adv350Common_38_2.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_38_2 (by decide +kernel)
private theorem leaf_adv350Common_38_3_valid : leaf_adv350Common_38_3.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_38_3 (by decide +kernel)
private theorem leaf_adv350Common_38_4_valid : leaf_adv350Common_38_4.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv350Common_38_4 (by decide +kernel)
private theorem leaf_adv350Common_38_5_valid : leaf_adv350Common_38_5.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_adv350Common_38_5 (by decide +kernel)
private theorem leaf_adv350Common_38_6_valid : leaf_adv350Common_38_6.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv350Common_38_6 (by decide +kernel)
private theorem leaf_adv350Common_38_7_valid : leaf_adv350Common_38_7.Valid model_adv350Common_38 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350Common_38_7 (by decide +kernel)
private theorem leaf_adv350Common_38_8_valid : leaf_adv350Common_38_8.Valid model_adv350Common_38 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350Common_38_8 (by decide +kernel)
private theorem leaf_adv350Common_38_9_valid : leaf_adv350Common_38_9.Valid model_adv350Common_38 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_38_9 (by decide +kernel)
private theorem leaf_adv350Common_38_10_valid : leaf_adv350Common_38_10.Valid model_adv350Common_38 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_adv350Common_38_10 (by decide +kernel)
private theorem leaf_adv350Common_38_11_valid : leaf_adv350Common_38_11.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_38_11 (by decide +kernel)
private theorem leaf_adv350Common_38_12_valid : leaf_adv350Common_38_12.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_38_12 (by decide +kernel)
private theorem leaf_adv350Common_38_13_valid : leaf_adv350Common_38_13.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_38_13 (by decide +kernel)
private theorem leaf_adv350Common_38_14_valid : leaf_adv350Common_38_14.Valid model_adv350Common_38 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_38_14 (by decide +kernel)
private theorem leaf_adv350Common_38_15_valid : leaf_adv350Common_38_15.Valid model_adv350Common_38 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_38_15 (by decide +kernel)
private theorem leaf_adv350Common_38_16_valid : leaf_adv350Common_38_16.Valid model_adv350Common_38 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_38_16 (by decide +kernel)
private theorem leaf_adv350Common_38_17_valid : leaf_adv350Common_38_17.Valid model_adv350Common_38 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv350Common_38_17 (by decide +kernel)
private theorem leaf_adv350Common_38_18_valid : leaf_adv350Common_38_18.Valid model_adv350Common_38 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_adv350Common_38_18 (by decide +kernel)
private theorem leaf_adv350Common_38_19_valid : leaf_adv350Common_38_19.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv350Common_38_19 (by decide +kernel)
private theorem leaf_adv350Common_38_20_valid : leaf_adv350Common_38_20.Valid model_adv350Common_38 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv350Common_38_20 (by decide +kernel)

private theorem valid_adv350Common_38 : tree_adv350Common_38.Valid model_adv350Common_38 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_38_0_valid,leaf_adv350Common_38_1_valid⟩,⟨leaf_adv350Common_38_2_valid,leaf_adv350Common_38_3_valid⟩⟩,⟨⟨leaf_adv350Common_38_4_valid,leaf_adv350Common_38_5_valid⟩,⟨leaf_adv350Common_38_6_valid,⟨⟨⟨leaf_adv350Common_38_7_valid,leaf_adv350Common_38_8_valid⟩,leaf_adv350Common_38_9_valid⟩,leaf_adv350Common_38_10_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv350Common_38_11_valid,leaf_adv350Common_38_12_valid⟩,⟨leaf_adv350Common_38_13_valid,⟨⟨⟨leaf_adv350Common_38_14_valid,leaf_adv350Common_38_15_valid⟩,leaf_adv350Common_38_16_valid⟩,leaf_adv350Common_38_17_valid⟩⟩⟩,⟨leaf_adv350Common_38_18_valid,⟨leaf_adv350Common_38_19_valid,leaf_adv350Common_38_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_38 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_38.orders model_adv350Common_38.signs := by
    simpa only [model_adv350Common_38,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_38.orders model_adv350Common_38.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_38.orders model_adv350Common_38.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_38.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_37_0_valid
    · exact cap_adv350Common_37_2_valid
    · exact cap_adv350Common_37_1_valid
    · exact cap_adv350Common_37_4_valid
    · exact cap_adv350Common_37_6_valid
    · exact cap_adv350Common_37_7_valid
    · exact cap_adv350Common_37_8_valid
    · exact cap_adv350Common_37_9_valid
  have hExtra : model_adv350Common_38.extra.eval (chartPoint p X)≤model_adv350Common_38.extra.bound := by
    simp only [model_adv350Common_38,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_38.signs i (model_adv350Common_38.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_38 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_38,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_38 valid_adv350Common_38
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![false,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_37 p ha hb X h
  · exact middlePrimal_replay_adv350Common_38 p ha hb X h

#print axioms solution
