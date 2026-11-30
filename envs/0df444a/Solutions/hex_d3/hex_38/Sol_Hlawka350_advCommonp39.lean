-- Prove2me | solution 1 for Hlawka350.advCommonp39
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:34:20.943665+00:00
-- url     : https://prove2.me/submissions/e98c96af-3d3d-4563-a40c-89e1fb7f6083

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
private def cap_adv350Common_194_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_194_0_valid : cap_adv350Common_194_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_194_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_194_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_194_1_valid : cap_adv350Common_194_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_194_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_194_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_194_2_valid : cap_adv350Common_194_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_194_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_194_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_194_3_valid : cap_adv350Common_194_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_194_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_194_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_194_4_valid : cap_adv350Common_194_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_194_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_194_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_194_5_valid : cap_adv350Common_194_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_194_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_194_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_194_6_valid : cap_adv350Common_194_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_194_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_194_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_194_7_valid : cap_adv350Common_194_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_194_7) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_194_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_194_8_valid : cap_adv350Common_194_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_194_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_194 : ChartReplay 64 108 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 439218391055018865070126961855692422500232097088746011150222475624125913616988010667251296745195254984571588847192816239868647189690688815177375102554272728503814989526342271877544511029812621741628184188964953613402993989531038271560247489939868382330596652684458814827709457240137932356543383390954181012623227817816814351426179092915681444804356014457825888008089886172376730924620435675069476104718789333905708113638090714034522216519204102528596984003248794953053564451888532357304171312936057481708723177533216902171377861761079315384458717318266585938909443447821233243972889924052870760776346349208358259348767032247663310793444033318950697567599531297705225912658840610613977573568031669687453039999486934291080766690477979014227887845823959122023572441249399700594184625121116449526764870267473563321430246403166219456724317881452387229007786688617359345578062688143227240938024976020339759431192877407675534278188837296075577922117478870331215887348069551039782529835133229033206037400886414683978808939120066348272837668869944672691986874259388170143143454683477060906345763799769993845864751575416340396302293419469793098891577985305998653316030332406885878014906506550108492958167399362562299981297605190901123309534778878890475484360036965828108201020216551807187832079502309317894187662829694705816436062457901875190983527093397357168209266511063202324119596940331422166363431053376508379665567619979735938837178032357773849125891817607979345336540801139453561730065012614436711619144056192004467139670380291475436944214969553522963371198192254823778658218557386772370371279414980780540939006148024023454869488526693379623849145116457736318649938948890842632347760635013954549792077981323455901049955255891914122048330656419259910150842741324037785533449082862091659635261062384601120277578990424056466213061179680450365029672047503815281778784561485341093926312967346684018297220313491534502241734850458179830484921656909243480509242144422292529339088242510959188361641377852268270794960036373604782400419459263254008075397655532584626113625127966130491087306436184726279177431561609257434503674892785981575285755784117704009080356379298837643278273230696425426191550590665613041094986641694120206549304023360582498050916350033836714141155144057551596699506084686998100209223846790230853935189374974639468021652303616920551717851924017103700448731923209986829202283220193576837303097643003705919486890121521453091332937250795449420048594698530692596724869434332010318332300243294458787742559544721315807927472603902941740322589037779481476909007387210205255628630792698600611708591922189377629620808790031376032051666556501922726280667768655980803771887270574316118348727685133578981684298075614792490115264424312503570166425630053388301183543859450609748614970344681673491214939 j.val
  caps := ![cap_adv350Common_194_0,cap_adv350Common_194_1,cap_adv350Common_194_2,cap_adv350Common_194_3,cap_adv350Common_194_4,cap_adv350Common_194_5,cap_adv350Common_194_6,cap_adv350Common_194_7,cap_adv350Common_194_8]
  extra := asRow 0 0

private def leaf_adv350Common_194_0 : ReplayLeaf 108 9 := (decodeReplayLeaf 11 1780960361755325632717077828680440580496099556578876510510679567117837590337567737591980931735434805112379185242923731584995120954202849742303511966624142706442614440192 (-225161043707436580317/50000000000000000000:ℚ) true)
private def leaf_adv350Common_194_1 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 233522930490152088961769192220978308915871477056907516273879021673296475882173325172584522650845264870508955899821718907525105613490047416019438212502181279928156281735526955496913942773019376718499571898662265150995359178763686064774198410182913 (-287104128338364447411/62500000000000000000:ℚ) true)
private def leaf_adv350Common_194_2 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3468538237240770938020379096761661708776124079992719490515706599457797209091404621194490634846199901902819589090375073867946927858810586907729511867895906889304549162776163182616475085511288545410859222660365363627200953464259255781966304485933312 (-113999726439758877/25000000000000000:ℚ) true)
private def leaf_adv350Common_194_3 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 2561631960903471107820774263510255857585817413159660945351675356855750553897186444146472392483594191956037456798503072686906782968869684759293430809294469138000072557203959749202438778180851424026212651147778111619351512284178298570184780399345920 (-567198186973838223/125000000000000000:ℚ) true)
private def leaf_adv350Common_194_4 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1173892611211928879528599041333705637869219230635386370258272096643785395183475796595925154103799223395991008731580294221232941139539638767561053935170673804302617989960056941116327387253408964044988977624080709552473933747104459587625104408936705 (-23177268589373757687/5000000000000000000:ℚ) true)
private def leaf_adv350Common_194_5 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1820043448223667947656443095607910189039884677390040176924017129308728046012569075652145078763140221517177584572375675896702861534833047168191997161566730564604438155817117341630286066906658963742452036774245049063904928053003642309307372831604994 (-231911203661506824891/50000000000000000000:ℚ) true)
private def leaf_adv350Common_194_6 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 712726898521329975499894508308500486987188030728327171162506262517970737895435699894047100579181716110817502928940171134379009637724857592690978307826552232449012988391743458018240926630896278377138814777947293150227141802875248612297481740447873 (-92673340314653155899/20000000000000000000:ℚ) true)
private def leaf_adv350Common_194_7 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1625093653552805341104787043702843485287063817516477462437325976324552724459108726083749302833376364096363503635903917385563933379876080112645110025855327802074785913415290246357649659095747611583821026117144745074119598921759410659341468005662981 (-2310180328208599161/500000000000000000:ℚ) true)
private def leaf_adv350Common_194_8 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1230459930245323782715300778950473968102475719587602889712148153769905033112388682123891767883554755637127883653557469512054009235512140424387013198559130564970277944251175582073893850820498705692501941324873838954094835582647230239404290911338757 (-2223345628884035199117/500000000000000000000:ℚ) true)
private def leaf_adv350Common_194_9 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1706150557937520649425191927191883972306947321142178404035546665499484810704868868822611839827007637927231579929277034938613562769162483616288779707602221706094112322119256097780065181701192989934783437445678220417243719645109285194994001862111494 (-288312309275524113441/62500000000000000000:ℚ) true)
private def leaf_adv350Common_194_10 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 740811585529227168706000329463168722111367129769487366722040796745171371485829317282834944710477752742969003491642203663760091230420190578000442799661522848986086286426243227378561895578467368438219149295378739000591478196287950992156738802860295 (-575656024490061616881/125000000000000000000:ℚ) true)
private def leaf_adv350Common_194_11 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 795896677885601576428498941230192976083470945820902733110314543048892558531102814337089956045638238488064424215282996562763997652964748615254828152654756383629297619761905234758740052280113724707273184652094383683431847918578452065319783674872069 (-135355405958767679913/31250000000000000000:ℚ) true)
private def leaf_adv350Common_194_12 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1245994867104982362334891585537473880095202267031722216415461981118003257668798108257668648940531522250129279316602421268701685710167677341821083346913817588624712353627985890442110487383093563067911280405065514163643884234869902451674854325428485 (-459856728794986097247/100000000000000000000:ℚ) true)
private def leaf_adv350Common_194_13 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 364480077164912118398001701488269050240768856091209491494441341976214801179257761329644030570453095803510984846351718442794588728846929719629219137617439487208626653559350765823816716920701190834818519544929979488732485973877320682459089469538565 (-2232874708765592866449/500000000000000000000:ℚ) true)
private def leaf_adv350Common_194_14 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 845638659020589774446912974483852269665080730163969426202679026158283039315609552880390082698362164391907977709583022203126744365693195118410799323175908948049473144461307998892884377573784553846523610987480836819126856258082558642187127452664072 (-1144953386726909963547/250000000000000000000:ℚ) true)
private def leaf_adv350Common_194_15 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 3092516895735310878095376630015080463244614452134036316713178064731127693636391964543384389687732555193664117184068867686416161204303439831487019051975896292867265092224952466465714974007007321148060544042878354520808850064384594109923007248040192 (-2284353576772063839/500000000000000000:ℚ) true)
private def leaf_adv350Common_194_16 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1979413811851801353372345467707245141568798918964528258364582565242537484625237039038674862506125880706380420973435411741337177556638239062098010093659194574087776031666111871193093118988214217018549231152575897751478664075683055039629315296374912 (-556935373979927767047/125000000000000000000:ℚ) true)
private def leaf_adv350Common_194_17 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1781809574404162539056893385721047518008012204005220195967902450049329064823442785148348092903596483736775736237585428348865854162518881479245343480586790624044599089828788220859522805822036486689680764435886624956834510738783530824423759886504066 (-224181348234588099783/50000000000000000000:ℚ) true)
private def leaf_adv350Common_194_18 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 2174228240620289953427774141237039996868014667424924802963302217635735088644581308571679709315501228382826542026650543462106339915287371474654034924347603181816365758890721674184642922340357101169566881596356329384661145090093799020534955271880968 (-2269518112002343893/500000000000000000:ℚ) true)
private def leaf_adv350Common_194_19 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1710802670116365832434441561585787130439559139140483688745191273543691730600787721358769246973576399923961906729989947166193943829828395270294425913038364114252109497308490494522198798143275047069432001085903306759438856207485614247567561312559232 (-557341927409401857729/125000000000000000000:ℚ) true)
private def leaf_adv350Common_194_20 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1380042117530755284620117383946931972174803674716107558455896737718486085604744935715690140089526576361753909927816495409409669361673911491493354541574019480532474207456966618651247137148370728382825198533377715745049134680200009984256821515354369 (-2294939414936307497949/500000000000000000000:ℚ) true)
private def leaf_adv350Common_194_21 : ReplayLeaf 108 9 := (decodeReplayLeaf 16 1738017467757017855929555412245763792329235608014810465123546599178791057958576653731361088851770532749970592402164433935467279528709206873344929281876976194068731403078405888513509072964911563084775357685868631856112838958251746991215188917715205 (-1158209562627293433/250000000000000000:ℚ) true)

private def tree_adv350Common_194 : ChartTree 108 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_194_0)
          (.leaf leaf_adv350Common_194_1))
        (.split 2 true
          (.split 0 false
            (.split 2 false
              (.leaf leaf_adv350Common_194_2)
              (.leaf leaf_adv350Common_194_3))
            (.leaf leaf_adv350Common_194_4))
          (.leaf leaf_adv350Common_194_5)))
      (.split 0 false
        (.leaf leaf_adv350Common_194_6)
        (.split 2 false
          (.split 1 false
            (.split 2 true
              (.leaf leaf_adv350Common_194_7)
              (.leaf leaf_adv350Common_194_8))
            (.split 2 true
              (.split 0 false
                (.leaf leaf_adv350Common_194_9)
                (.leaf leaf_adv350Common_194_10))
              (.leaf leaf_adv350Common_194_11)))
          (.split 2 true
            (.leaf leaf_adv350Common_194_12)
            (.leaf leaf_adv350Common_194_13)))))
    (.split 0 false
      (.split 1 false
        (.leaf leaf_adv350Common_194_14)
        (.split 2 false
          (.split 0 true
            (.split 2 true
              (.leaf leaf_adv350Common_194_15)
              (.leaf leaf_adv350Common_194_16))
            (.leaf leaf_adv350Common_194_17))
          (.split 2 true
            (.leaf leaf_adv350Common_194_18)
            (.leaf leaf_adv350Common_194_19))))
      (.split 0 true
        (.leaf leaf_adv350Common_194_20)
        (.leaf leaf_adv350Common_194_21)))

private theorem support_adv350Common_194 : ∀ j, ((model_adv350Common_194.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_194_0_valid : leaf_adv350Common_194_0.Valid model_adv350Common_194 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_194_0 (by decide +kernel)
private theorem leaf_adv350Common_194_1_valid : leaf_adv350Common_194_1.Valid model_adv350Common_194 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_194_1 (by decide +kernel)
private theorem leaf_adv350Common_194_2_valid : leaf_adv350Common_194_2.Valid model_adv350Common_194 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv350Common_194_2 (by decide +kernel)
private theorem leaf_adv350Common_194_3_valid : leaf_adv350Common_194_3.Valid model_adv350Common_194 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv350Common_194_3 (by decide +kernel)
private theorem leaf_adv350Common_194_4_valid : leaf_adv350Common_194_4.Valid model_adv350Common_194 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv350Common_194_4 (by decide +kernel)
private theorem leaf_adv350Common_194_5_valid : leaf_adv350Common_194_5.Valid model_adv350Common_194 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_adv350Common_194_5 (by decide +kernel)
private theorem leaf_adv350Common_194_6_valid : leaf_adv350Common_194_6.Valid model_adv350Common_194 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv350Common_194_6 (by decide +kernel)
private theorem leaf_adv350Common_194_7_valid : leaf_adv350Common_194_7.Valid model_adv350Common_194 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv350Common_194_7 (by decide +kernel)
private theorem leaf_adv350Common_194_8_valid : leaf_adv350Common_194_8.Valid model_adv350Common_194 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350Common_194_8 (by decide +kernel)
private theorem leaf_adv350Common_194_9_valid : leaf_adv350Common_194_9.Valid model_adv350Common_194 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_194_9 (by decide +kernel)
private theorem leaf_adv350Common_194_10_valid : leaf_adv350Common_194_10.Valid model_adv350Common_194 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv350Common_194_10 (by decide +kernel)
private theorem leaf_adv350Common_194_11_valid : leaf_adv350Common_194_11.Valid model_adv350Common_194 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_adv350Common_194_11 (by decide +kernel)
private theorem leaf_adv350Common_194_12_valid : leaf_adv350Common_194_12.Valid model_adv350Common_194 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv350Common_194_12 (by decide +kernel)
private theorem leaf_adv350Common_194_13_valid : leaf_adv350Common_194_13.Valid model_adv350Common_194 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv350Common_194_13 (by decide +kernel)
private theorem leaf_adv350Common_194_14_valid : leaf_adv350Common_194_14.Valid model_adv350Common_194 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv350Common_194_14 (by decide +kernel)
private theorem leaf_adv350Common_194_15_valid : leaf_adv350Common_194_15.Valid model_adv350Common_194 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_adv350Common_194_15 (by decide +kernel)
private theorem leaf_adv350Common_194_16_valid : leaf_adv350Common_194_16.Valid model_adv350Common_194 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv350Common_194_16 (by decide +kernel)
private theorem leaf_adv350Common_194_17_valid : leaf_adv350Common_194_17.Valid model_adv350Common_194 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_adv350Common_194_17 (by decide +kernel)
private theorem leaf_adv350Common_194_18_valid : leaf_adv350Common_194_18.Valid model_adv350Common_194 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv350Common_194_18 (by decide +kernel)
private theorem leaf_adv350Common_194_19_valid : leaf_adv350Common_194_19.Valid model_adv350Common_194 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv350Common_194_19 (by decide +kernel)
private theorem leaf_adv350Common_194_20_valid : leaf_adv350Common_194_20.Valid model_adv350Common_194 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv350Common_194_20 (by decide +kernel)
private theorem leaf_adv350Common_194_21_valid : leaf_adv350Common_194_21.Valid model_adv350Common_194 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_194) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv350Common_194_21 (by decide +kernel)

private theorem valid_adv350Common_194 : tree_adv350Common_194.Valid model_adv350Common_194 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_194_0_valid,leaf_adv350Common_194_1_valid⟩,⟨⟨⟨leaf_adv350Common_194_2_valid,leaf_adv350Common_194_3_valid⟩,leaf_adv350Common_194_4_valid⟩,leaf_adv350Common_194_5_valid⟩⟩,⟨leaf_adv350Common_194_6_valid,⟨⟨⟨leaf_adv350Common_194_7_valid,leaf_adv350Common_194_8_valid⟩,⟨⟨leaf_adv350Common_194_9_valid,leaf_adv350Common_194_10_valid⟩,leaf_adv350Common_194_11_valid⟩⟩,⟨leaf_adv350Common_194_12_valid,leaf_adv350Common_194_13_valid⟩⟩⟩⟩,⟨⟨leaf_adv350Common_194_14_valid,⟨⟨⟨leaf_adv350Common_194_15_valid,leaf_adv350Common_194_16_valid⟩,leaf_adv350Common_194_17_valid⟩,⟨leaf_adv350Common_194_18_valid,leaf_adv350Common_194_19_valid⟩⟩⟩,⟨leaf_adv350Common_194_20_valid,leaf_adv350Common_194_21_valid⟩⟩⟩

theorem middlePrimal_replay_adv350Common_194 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_194.orders model_adv350Common_194.signs := by
    simpa only [model_adv350Common_194,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_194.orders model_adv350Common_194.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_194.orders model_adv350Common_194.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_194.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_194_0_valid
    · exact cap_adv350Common_194_1_valid
    · exact cap_adv350Common_194_2_valid
    · exact cap_adv350Common_194_3_valid
    · exact cap_adv350Common_194_4_valid
    · exact cap_adv350Common_194_5_valid
    · exact cap_adv350Common_194_6_valid
    · exact cap_adv350Common_194_7_valid
    · exact cap_adv350Common_194_8_valid
  have hExtra : model_adv350Common_194.extra.eval (chartPoint p X)≤model_adv350Common_194.extra.bound := by
    simp only [model_adv350Common_194,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_194.signs i (model_adv350Common_194.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_194 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_194,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_194 valid_adv350Common_194
private def cap_adv350Common_195_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_195_4_valid : cap_adv350Common_195_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_195_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_195 : ChartReplay 64 90 10 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 30556074261316304712752649279079256330873186179834602211252687052228880760056444417001673392956832670805877852057553619358069499763652530712925472186274865260608737496497922173611574289395631178625997428800662981846060284972733270076922926946879212893757378867284349701850141421144043869631005351707618839007796023697712036138831094281107628025863006214102781670631200147254454154829383825007558572846105789681242571997967123587526765621328465383607650276265580874672442630932937294548223224876097219670154404777014026593163289045787858404698373989074982011691428941046578656723263660097762302016890931949444051622004712139364558901989754105529204577611799839705050878270964216351877479835021344957706806092737327768650263955605145528730312723278941038238359995971231714452215486879214555836942909659184957807919865456374517046532150123530475057972842763323569492894611752228296092335978081699659172528124686871485322750399345996196770757135308802401726551309408864951676425121073732049835296347870228007763056389502782996958125505105913938222928416068475499024719804642768147591537740145580006403296951953275676004685196702432124059485076380698838198362586051247239355305472347948417481729483467409469823999118901604681718996871051935555751017797020664793333327332446237622551858955720669409067405397637936939739553304394722918741129139571705550504821061216958185288342183618034358139425104170443924290032006837404006486388103530170656437897980927916133848938722626142896465524198198130374963573408751686946102667391439630834100441788271164975666947966231961650006787516506129929106996366905827970114236295612350544330860607582209316780631587656225977006023471708295799463086462400341536454451982597390565934344545381783157842946792252845317108829327537944519717010864932210499568589199556961143354161047920664525171194967545883803555587901273106939862557756110005728344861799758697916055189306757271039306319494136586344405277541502359839366899243049248468476029289456517165284683166039874882121337577031311584858068997024251172127834075442206332676666286017411427121576674223358639867067470831858629780130226187447246875882759207159573179272736661419849350261572629131708489506277052897831375968350874455889563583468615420584141406823306060910703901043175179507010949327259671218555237653076940276172296661447047002993401359072 j.val
  caps := ![cap_adv350Common_194_0,cap_adv350Common_194_1,cap_adv350Common_194_3,cap_adv350Common_194_4,cap_adv350Common_195_4,cap_adv350Common_194_2,cap_adv350Common_194_5,cap_adv350Common_194_6,cap_adv350Common_194_7,cap_adv350Common_194_8]
  extra := asRow 0 0

private def leaf_adv350Common_195_0 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 320967844795428830117978635206002204186201358382347357992208227615677077862070642896744472139323215965347957724209672064100186931797885405552694940718333695854372728691942279436412600722662779289366360504229706559559652240502930840646953261433088 (-2242075352590356228951/500000000000000000000:ℚ) true)
private def leaf_adv350Common_195_1 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 272326815355943683937790967264261525926826951394643606152765547321519838034632563172534599061895539588964672522494339603244753997298352138416323299623931841729247316336078183301634402123352060486889201452716695587452762564262528697038308746821889 (-1146501582486904154313/250000000000000000000:ℚ) true)
private def leaf_adv350Common_195_2 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 3430069368006369598337323552511642563474403370843636067620019056588664426146575864757087849664178020294632709333460297522596636546138436505281531877677280074894640588857139580846972028433355913965738400087157012810170668507170539932646257458249984 (-35792060719209987/7812500000000000:ℚ) true)
private def leaf_adv350Common_195_3 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 2407022820049727770695194192123602860330285221959703723731267839371890079770655426977308560699791736231333140523754300207930739027091545917897798378961926632102554779568420007633570675483202252782330675154523228412152785964156088743150703183233280 (-9102191124537327/2000000000000000:ℚ) true)
private def leaf_adv350Common_195_4 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 1731241358558917937880040626183771256271966714216052649477160322516585084824587230358078015197489855549493979434564054570373478799096834601522240651397898695499065817782318710473659394765719725926896601914714850010329792418804341736669206006563072 (-573260886039576558237/125000000000000000000:ℚ) true)
private def leaf_adv350Common_195_5 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 1320339607508131363636247992490606150948268154543188286574054083863725913552089876658602352946712723628606709801862047042447867697228458089229565756709674678485514545910129760664721640537400327531344691057426299633979313228161778914472273103732993 (-288401230234259555883/62500000000000000000:ℚ) true)
private def leaf_adv350Common_195_6 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 748464851188428336636481838931413362065396144593034626718297384152584507916263689621933051436124996956670356739440497997234415737541981840702282624241201406423028309891070787376784319255761491303446987088340007508233138159992978269531518612373761 (-566101070940769877793/125000000000000000000:ℚ) true)
private def leaf_adv350Common_195_7 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 878848939325931021158166891327237804296392582487851245218823762359131850289138274900812114535626529672285865743035111045010872007368402477786768254964360915725396154117762788878113359093444686244566470553271308756838988107259352117248397530988801 (-36112353823824007029/7812500000000000000:ℚ) true)
private def leaf_adv350Common_195_8 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 279128997532353654832775206967363365253371700785984958616530689604198096568350051582788137181835606956520821119932317762276775374165956405383770777319120253675359540923302263814741109074322485632064369978406058603123238113141128186233066230612097 (-1158862463518811621697/250000000000000000000:ℚ) true)
private def leaf_adv350Common_195_9 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 1943813360935449949121969504739150620502097194672042139346754822288287194068277772678415001771900373224359605055374807305904233471340373886175402616657676073617271370429228202975794936232948053523914117273290341414305048033799467782523002764919046 (-144388627526850944187/31250000000000000000:ℚ) true)
private def leaf_adv350Common_195_10 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 833453930568688660788485936862031883540029839213344984241950543925724044803264241283153879583520055221351113730915603978866089125445550488804550026768672540710469032705096365697436164429118645175689047214388367934710247065507228057779732475302151 (-57630263146796762607/12500000000000000000:ℚ) true)
private def leaf_adv350Common_195_11 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 519068536755141235789092328675339291183056352345269067191077608921060971999230549879407403586727201085543636883386662214169371286083989693343542193905041427663674506356165768159677615294915458752853709477633981488483016087466132557890250478330120 (-46022985236701947/10000000000000000:ℚ) true)
private def leaf_adv350Common_195_12 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 1723903208675533264428403004795265990541530765067460167159916553016569099272205845677233285283674828445597666408391711811489526312591661525078947180888944974725133532943337429353535084955449916077952131722745874780470910975704437050397722196148486 (-1118567531629200506013/250000000000000000000:ℚ) true)
private def leaf_adv350Common_195_13 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 1221605953143439811299609737003049624611218868538113836850289786583480402677950583238394100433062010783397998294330471601221558383653706808022677048238689130835914000180666451366535913646766755611326773113072664631451852804519718906825088758284550 (-8905159641461659593/1953125000000000000:ℚ) true)
private def leaf_adv350Common_195_14 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 679836969425012152510160295624165662936600036883475755988786466680982285400036660213663489382042667754446981512186810235664072051703563322013492649608674984163329975739863238454365646959810909688010289593118308024715688888767567949186744120746249 (-2287910834751028537443/500000000000000000000:ℚ) true)
private def leaf_adv350Common_195_15 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 2650926363618204946477435416467533756216756561037996296093431742158552441289036200726725125992415047852604798680421230732064937170702901173462937954347977847848116792119256456682248168848181012898569201759877299809819128605227321555587081933259008 (-1150090791028267271211/250000000000000000000:ℚ) true)
private def leaf_adv350Common_195_16 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 1097200104602053727541200452755574746687205632952453975791540336018351482076913996950474315836855071477498357262105238133339273038198178278906787599052970623394484667069138767845096552013239121275334064279443098239257219788074882298900258405249154 (-2247134312101288784247/500000000000000000000:ℚ) true)
private def leaf_adv350Common_195_17 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 321763708783697033143350111243373876024270759237202963811399165393300413094441063236656968491003701841926286331480387124941137000149696460746159614313003813842985306425547401077646622686368379973414385538698726409689886072812271288921111792369924 (-1139383970634332774079/250000000000000000000:ℚ) true)
private def leaf_adv350Common_195_18 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 1261953769866687880396153689518099779905103886262142790859773219414896506217092041797669379731634160500522743517022639293707480332764254034776448456031664186723873544220054062409871494893915511882944029630144231552462950725898463358511955538182401 (-457898568785883488499/100000000000000000000:ℚ) true)
private def leaf_adv350Common_195_19 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 100060798330865322474313529811958194562200529581682334993120224038834192073793646676059807495152849231386919178272223117768799823031612209118913443555971405646420840060254093505277677226751328829255494877702465345107572741914325038238355552305414 (-566398375668837349623/125000000000000000000:ℚ) true)

private def tree_adv350Common_195 : ChartTree 90 10 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_195_0)
          (.leaf leaf_adv350Common_195_1))
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_195_2)
              (.leaf leaf_adv350Common_195_3))
            (.leaf leaf_adv350Common_195_4))
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv350Common_195_5)
              (.leaf leaf_adv350Common_195_6))
            (.leaf leaf_adv350Common_195_7))))
      (.split 0 false
        (.leaf leaf_adv350Common_195_8)
        (.split 1 false
          (.leaf leaf_adv350Common_195_9)
          (.split 2 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_adv350Common_195_10)
                (.leaf leaf_adv350Common_195_11))
              (.leaf leaf_adv350Common_195_12))
            (.leaf leaf_adv350Common_195_13)))))
    (.split 0 false
      (.split 1 false
        (.leaf leaf_adv350Common_195_14)
        (.split 0 true
          (.leaf leaf_adv350Common_195_15)
          (.leaf leaf_adv350Common_195_16)))
      (.split 1 false
        (.leaf leaf_adv350Common_195_17)
        (.split 0 true
          (.leaf leaf_adv350Common_195_18)
          (.leaf leaf_adv350Common_195_19))))

private theorem support_adv350Common_195 : ∀ j, ((model_adv350Common_195.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_195_0_valid : leaf_adv350Common_195_0.Valid model_adv350Common_195 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_195_0 (by decide +kernel)
private theorem leaf_adv350Common_195_1_valid : leaf_adv350Common_195_1.Valid model_adv350Common_195 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_195_1 (by decide +kernel)
private theorem leaf_adv350Common_195_2_valid : leaf_adv350Common_195_2.Valid model_adv350Common_195 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_195_2 (by decide +kernel)
private theorem leaf_adv350Common_195_3_valid : leaf_adv350Common_195_3.Valid model_adv350Common_195 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_195_3 (by decide +kernel)
private theorem leaf_adv350Common_195_4_valid : leaf_adv350Common_195_4.Valid model_adv350Common_195 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_adv350Common_195_4 (by decide +kernel)
private theorem leaf_adv350Common_195_5_valid : leaf_adv350Common_195_5.Valid model_adv350Common_195 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_adv350Common_195_5 (by decide +kernel)
private theorem leaf_adv350Common_195_6_valid : leaf_adv350Common_195_6.Valid model_adv350Common_195 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_adv350Common_195_6 (by decide +kernel)
private theorem leaf_adv350Common_195_7_valid : leaf_adv350Common_195_7.Valid model_adv350Common_195 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_adv350Common_195_7 (by decide +kernel)
private theorem leaf_adv350Common_195_8_valid : leaf_adv350Common_195_8.Valid model_adv350Common_195 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv350Common_195_8 (by decide +kernel)
private theorem leaf_adv350Common_195_9_valid : leaf_adv350Common_195_9.Valid model_adv350Common_195 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_adv350Common_195_9 (by decide +kernel)
private theorem leaf_adv350Common_195_10_valid : leaf_adv350Common_195_10.Valid model_adv350Common_195 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_adv350Common_195_10 (by decide +kernel)
private theorem leaf_adv350Common_195_11_valid : leaf_adv350Common_195_11.Valid model_adv350Common_195 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_adv350Common_195_11 (by decide +kernel)
private theorem leaf_adv350Common_195_12_valid : leaf_adv350Common_195_12.Valid model_adv350Common_195 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv350Common_195_12 (by decide +kernel)
private theorem leaf_adv350Common_195_13_valid : leaf_adv350Common_195_13.Valid model_adv350Common_195 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_adv350Common_195_13 (by decide +kernel)
private theorem leaf_adv350Common_195_14_valid : leaf_adv350Common_195_14.Valid model_adv350Common_195 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv350Common_195_14 (by decide +kernel)
private theorem leaf_adv350Common_195_15_valid : leaf_adv350Common_195_15.Valid model_adv350Common_195 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_adv350Common_195_15 (by decide +kernel)
private theorem leaf_adv350Common_195_16_valid : leaf_adv350Common_195_16.Valid model_adv350Common_195 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv350Common_195_16 (by decide +kernel)
private theorem leaf_adv350Common_195_17_valid : leaf_adv350Common_195_17.Valid model_adv350Common_195 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv350Common_195_17 (by decide +kernel)
private theorem leaf_adv350Common_195_18_valid : leaf_adv350Common_195_18.Valid model_adv350Common_195 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv350Common_195_18 (by decide +kernel)
private theorem leaf_adv350Common_195_19_valid : leaf_adv350Common_195_19.Valid model_adv350Common_195 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_195) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv350Common_195_19 (by decide +kernel)

private theorem valid_adv350Common_195 : tree_adv350Common_195.Valid model_adv350Common_195 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_195_0_valid,leaf_adv350Common_195_1_valid⟩,⟨⟨⟨leaf_adv350Common_195_2_valid,leaf_adv350Common_195_3_valid⟩,leaf_adv350Common_195_4_valid⟩,⟨⟨leaf_adv350Common_195_5_valid,leaf_adv350Common_195_6_valid⟩,leaf_adv350Common_195_7_valid⟩⟩⟩,⟨leaf_adv350Common_195_8_valid,⟨leaf_adv350Common_195_9_valid,⟨⟨⟨leaf_adv350Common_195_10_valid,leaf_adv350Common_195_11_valid⟩,leaf_adv350Common_195_12_valid⟩,leaf_adv350Common_195_13_valid⟩⟩⟩⟩,⟨⟨leaf_adv350Common_195_14_valid,⟨leaf_adv350Common_195_15_valid,leaf_adv350Common_195_16_valid⟩⟩,⟨leaf_adv350Common_195_17_valid,⟨leaf_adv350Common_195_18_valid,leaf_adv350Common_195_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_195 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_195.orders model_adv350Common_195.signs := by
    simpa only [model_adv350Common_195,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_195.orders model_adv350Common_195.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_195.orders model_adv350Common_195.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_195.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_194_0_valid
    · exact cap_adv350Common_194_1_valid
    · exact cap_adv350Common_194_3_valid
    · exact cap_adv350Common_194_4_valid
    · exact cap_adv350Common_195_4_valid
    · exact cap_adv350Common_194_2_valid
    · exact cap_adv350Common_194_5_valid
    · exact cap_adv350Common_194_6_valid
    · exact cap_adv350Common_194_7_valid
    · exact cap_adv350Common_194_8_valid
  have hExtra : model_adv350Common_195.extra.eval (chartPoint p X)≤model_adv350Common_195.extra.bound := by
    simp only [model_adv350Common_195,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_195.signs i (model_adv350Common_195.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_195 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_195,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_195 valid_adv350Common_195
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_194 p ha hb X h
  · exact middlePrimal_replay_adv350Common_195 p ha hb X h

#print axioms solution
