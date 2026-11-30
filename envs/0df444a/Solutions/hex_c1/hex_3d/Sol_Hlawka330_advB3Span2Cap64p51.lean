-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p51
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:38:01.946718+00:00
-- url     : https://prove2.me/submissions/4d830ff0-ba29-4bd4-b529-da5966af0f80

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_Hlawka330_advB3Span2Cap64p51_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_0_0_valid : cap_Hlawka330_advB3Span2Cap64p51_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_0_1_valid : cap_Hlawka330_advB3Span2Cap64p51_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_0_2_valid : cap_Hlawka330_advB3Span2Cap64p51_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_0_3_valid : cap_Hlawka330_advB3Span2Cap64p51_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_0_4_valid : cap_Hlawka330_advB3Span2Cap64p51_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_0_5_valid : cap_Hlawka330_advB3Span2Cap64p51_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_0_6_valid : cap_Hlawka330_advB3Span2Cap64p51_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p51_0 : ChartReplay 64 27 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 576314726181634498909432812291781507040509672660503770763505254237883435782596829141164897155789924227137642406876252778962003467071466210583822296999847830372795376183333634295105702806828984583401069321090149832610214761001306422008347607919602891245914120905693299154181015535689158359966998990775602524539185220180068579050517255918390914132029203544830137064865247189220037010273764066678019634678781459989168914024614525338490230388155253448905804041194934907141608215184922753391988125164441024520587100275671428489505466564304583660221416857822258858749751460529584984630166936476014445630507433567204007309750339907755131169315101663258586057636423365220566238515592436679488387163873109843 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p51_0_0,cap_Hlawka330_advB3Span2Cap64p51_0_1,cap_Hlawka330_advB3Span2Cap64p51_0_2,cap_Hlawka330_advB3Span2Cap64p51_0_3,cap_Hlawka330_advB3Span2Cap64p51_0_4,cap_Hlawka330_advB3Span2Cap64p51_0_5,cap_Hlawka330_advB3Span2Cap64p51_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p51_0_0 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3926636194447480709020075795488697477200557491137657380640546340969841662752751381251363732446344139750788061286602652622431006584447601347134246288714444995415029171608734722360738743053192219727992520031580263844008564015740406041609142300184706 (-2261285377177764153/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_0_1 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3505787511007240046502212806337178057160551743402984882883989033779170670929298796148955771602676254904748108187645886475351512809755327782641259031547942507723079416394364907411940385493859713250991884203401512487725687466684793173584424683065474 (-100946278233402531/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_0_2 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3605372353042447745777393528519856713828484384475287680666505515008631837635632739531757376146032707095757924389810801659891628942017137394908967186002963580683697632631622082868579160411682251115016418837325981898284863168037515644920893687525504 (-2076274782940876224993/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_0_3 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3773726694006974446399671527205859801924219597954209344052111003651544736288032663410199447196448623309116423903106390158742685251405571849405400371971791208973800196417189441352246434906707176447544408274210377964569860943980348255548046091903108 (-86929090738059147/20000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_0_4 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3823953538769573401919558566305709058621677470138287972445500643591281319439525945769675490153278461549537336932510541972605831459001545991145549352497111711760690515158950457666629303915917471393950699664405400508693179262215851219829138308972804 (-27526901393825093259/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_0_5 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3666038286962896428061543724278650645883886863248931532936404481412941748230829563854638123433040239441004137914842167597314793016036982937263199099028571231701134411013541585767374491061197670574851489872077469114182973142076705293813218980696198 (-527802821508875229/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_0_6 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 3696600271567265888259758953283130407623063356109940493911770515382090100554826198612256916352901801177991527165645223170606763614180839722763786456209009186935250298635404588910879199896578936473500896363788341512963684474692839839060664508805250 (-532202868468921291/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p51_0 : ChartTree 27 7 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p51_0_0)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p51_0_1))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p51_0_2))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_0_3))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p51_0_4))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p51_0_5))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p51_0_6)

private theorem support_Hlawka330_advB3Span2Cap64p51_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p51_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p51_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p51_0_0.Valid model_Hlawka330_advB3Span2Cap64p51_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p51_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p51_0_1.Valid model_Hlawka330_advB3Span2Cap64p51_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p51_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p51_0_2.Valid model_Hlawka330_advB3Span2Cap64p51_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p51_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p51_0_3.Valid model_Hlawka330_advB3Span2Cap64p51_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p51_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p51_0_4.Valid model_Hlawka330_advB3Span2Cap64p51_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p51_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p51_0_5.Valid model_Hlawka330_advB3Span2Cap64p51_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p51_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p51_0_6.Valid model_Hlawka330_advB3Span2Cap64p51_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p51_0_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p51_0 : tree_Hlawka330_advB3Span2Cap64p51_0.Valid model_Hlawka330_advB3Span2Cap64p51_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p51_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p51_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_0_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_0_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_0_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_0_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_0_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p51_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p51_0.orders model_Hlawka330_advB3Span2Cap64p51_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p51_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p51_0.orders model_Hlawka330_advB3Span2Cap64p51_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p51_0.orders model_Hlawka330_advB3Span2Cap64p51_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p51_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p51_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p51_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p51_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p51_0.signs i (model_Hlawka330_advB3Span2Cap64p51_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p51_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p51_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p51_0 valid_Hlawka330_advB3Span2Cap64p51_0
private def cap_Hlawka330_advB3Span2Cap64p51_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_1_4_valid : cap_Hlawka330_advB3Span2Cap64p51_1_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_1_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p51_1 : ChartReplay 64 28 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 18339040882887974352253933928855368944995950877204745658561940922269739746588829514103036697055576524721077110835223930565565855311625422019481834159895534911166913399536261798682081781064320845415421326619341639313089860872968140024626019088875605967672586252645432532139819725605234035631043020788096684100129465762743274275159230044896984291362481252561009474021321035336891090205835862973750391980835174804474630057801622733535068633636981461395789932474490018118189801950185575465781480622846083163828490625437515211061683387081729855249608255014916241819477843717363154562750309524947562044951821239566590120857083698297480578949640843423551425826344537964441879486286134378329585330027557765262684698563181801588312538 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p51_0_0,cap_Hlawka330_advB3Span2Cap64p51_0_4,cap_Hlawka330_advB3Span2Cap64p51_0_1,cap_Hlawka330_advB3Span2Cap64p51_0_3,cap_Hlawka330_advB3Span2Cap64p51_1_4,cap_Hlawka330_advB3Span2Cap64p51_0_2,cap_Hlawka330_advB3Span2Cap64p51_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p51_1_0 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 3930425163414307996245751744920364259531758943925972908001764796275685018291472297865761887448301912892350656640913953353628806656196068675313108492068632990109453382501268066442051481336057173076825030595453193876406579872219083586182068445348352 (-565866846051432057/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_1_1 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 3689047234500009009778326913064333245500399400158620010862670879474592624613568662320263297913900026131912687110209819207834900353192556267493713454652046911393467100064450195231840443690611535699600685087464040972685095638893875500895416139403394 (-531115439788945629/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_1_2 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 3819182001410357812415781606395195684474807453668421987626763853759794528508681498127902024014677371432563372641177460347348892094364381709090399347628627917798997955701068043917425614952950197504307532447775668284543000496391855061412345436811394 (-2199404211732222201/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_1_3 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 3845046213565175057047448197603706024313153466916082435169943444970306887400734221640919192523939960883884251018205338639705686431613635477699677141241919993802967686709093937466410762404170966665900413834246832216038074138229677120962788262916224 (-553574755159364781/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_1_4 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 3812552510388986968581521063417026540332505957923605613758643292896053306673274817113705562590884195286740904301123860629839371750022809663793494506418434345636763751718867967005450159365136534635736891616415694419466601889874479178780108173979782 (-548896610876840757/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p51_1 : ChartTree 28 7 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_1_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p51_1_2))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p51_1_3))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p51_1_4)

private theorem support_Hlawka330_advB3Span2Cap64p51_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p51_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p51_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p51_1_0.Valid model_Hlawka330_advB3Span2Cap64p51_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p51_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p51_1_1.Valid model_Hlawka330_advB3Span2Cap64p51_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p51_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p51_1_2.Valid model_Hlawka330_advB3Span2Cap64p51_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p51_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p51_1_3.Valid model_Hlawka330_advB3Span2Cap64p51_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p51_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p51_1_4.Valid model_Hlawka330_advB3Span2Cap64p51_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p51_1_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p51_1 : tree_Hlawka330_advB3Span2Cap64p51_1.Valid model_Hlawka330_advB3Span2Cap64p51_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p51_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p51_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_1_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_1_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_1_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p51_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p51_1.orders model_Hlawka330_advB3Span2Cap64p51_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p51_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p51_1.orders model_Hlawka330_advB3Span2Cap64p51_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p51_1.orders model_Hlawka330_advB3Span2Cap64p51_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p51_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_1_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p51_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p51_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p51_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p51_1.signs i (model_Hlawka330_advB3Span2Cap64p51_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p51_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p51_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p51_1 valid_Hlawka330_advB3Span2Cap64p51_1
private def model_Hlawka330_advB3Span2Cap64p51_2 : ChartReplay 64 26 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2795040617992376079270537087663467506885543283338676843986468144746135825106745513476799028344375498368144750500434645118494297817904382325007510048135548946038012869722701312833323970082638238396357317132027675194629199976115291691627899938286249115186431894661396102382188649813968967796936842777782230512475118382075696672343825822816646410994889971664484370712462297181800394020462651544921847302116622818484134899533560346857484733374192822199188941840181744623796711033711574429734421656276175021809951499333476520302799058240707768306602153997560285932122708673307522289586430647627365044525802107895361860810723381779069607759954421455844861418051931015189604226612 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p51_0_6,cap_Hlawka330_advB3Span2Cap64p51_0_0,cap_Hlawka330_advB3Span2Cap64p51_0_3,cap_Hlawka330_advB3Span2Cap64p51_0_5,cap_Hlawka330_advB3Span2Cap64p51_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p51_2_0 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 3929455019408187147836416046246867672190181342556244308079987901240816290356144134583519372220345495729167995982352889943636305374788575512952849012249728572070085886118794999831830962961274595241220250385860829641742126804921456809048368742609152 (-226290865791981197643/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_2_1 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 3586363042053150177840881756281252771439415350966837724456872313634806304948908414855963833093912696779355879192933661841271861453000901817381124852044282257170340794931082924517069848723263586040428341887637766396274714693903915214725044382847106 (-2065327650018208113/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_2_2 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 3293498300164683467259370250185390263659593136497241793039050289016976280650745920471952414546181052100739158312141284843132671896245240942182111613710032539250028012967632993350337789363140703530756734012313893603216228651764983607501747774947458 (-1896671625591944097/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_2_3 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 3314929090176508396484768837256283386529154452736345938586689496528765891374928282783055145923638551265024457524710534671472698103127485902497504522437506557665658400695536743016316527492193881526132220424548903710924510820553371650599282646229122 (-1909013268561116859/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_2_4 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 3787751117222135544492458518506334537660737933609297988392171150598340669944145840346105525519133435071287517968896632462387095502904021785407432396284797398822826952891310467282427702299925407820490826813526902547341856350016365777922278950432898 (-2181303726797098311/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_2_5 : ReplayLeaf 26 5 := (decodeReplayLeaf 16 3753970174697224145671477283319637037843407802468986063312897663940455824064689894447440284909761668803488252701335569974398099054192274354867317071676071017851903102148497421933451586913903283221727218414769254803966112625052137812776855002792064 (-540462455700585693/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p51_2 : ChartTree 26 5 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p51_2_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p51_2_1))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_2_2))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p51_2_3))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p51_2_4))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p51_2_5)

private theorem support_Hlawka330_advB3Span2Cap64p51_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p51_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p51_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p51_2_0.Valid model_Hlawka330_advB3Span2Cap64p51_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p51_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p51_2_1.Valid model_Hlawka330_advB3Span2Cap64p51_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p51_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p51_2_2.Valid model_Hlawka330_advB3Span2Cap64p51_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p51_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p51_2_3.Valid model_Hlawka330_advB3Span2Cap64p51_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p51_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p51_2_4.Valid model_Hlawka330_advB3Span2Cap64p51_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p51_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p51_2_5.Valid model_Hlawka330_advB3Span2Cap64p51_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p51_2_5 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p51_2 : tree_Hlawka330_advB3Span2Cap64p51_2.Valid model_Hlawka330_advB3Span2Cap64p51_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p51_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p51_2_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_2_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_2_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_2_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_2_5_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p51_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p51_2.orders model_Hlawka330_advB3Span2Cap64p51_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p51_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p51_2.orders model_Hlawka330_advB3Span2Cap64p51_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p51_2.orders model_Hlawka330_advB3Span2Cap64p51_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p51_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p51_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p51_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p51_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p51_2.signs i (model_Hlawka330_advB3Span2Cap64p51_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p51_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p51_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p51_2 valid_Hlawka330_advB3Span2Cap64p51_2
private def cap_Hlawka330_advB3Span2Cap64p51_3_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_1_valid : cap_Hlawka330_advB3Span2Cap64p51_3_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_2_valid : cap_Hlawka330_advB3Span2Cap64p51_3_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_3_valid : cap_Hlawka330_advB3Span2Cap64p51_3_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_3) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_4_valid : cap_Hlawka330_advB3Span2Cap64p51_3_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_4) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_5_valid : cap_Hlawka330_advB3Span2Cap64p51_3_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_6_valid : cap_Hlawka330_advB3Span2Cap64p51_3_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_7_valid : cap_Hlawka330_advB3Span2Cap64p51_3_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4895679095981/5000000000000:ℚ),(481123/50000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_8_valid : cap_Hlawka330_advB3Span2Cap64p51_3_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_9_valid : cap_Hlawka330_advB3Span2Cap64p51_3_9.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_9) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_10 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4895679095981/5000000000000:ℚ),(9313609/100000000:ℚ),(481123/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_10_valid : cap_Hlawka330_advB3Span2Cap64p51_3_10.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_10) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_11 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(9313609/100000000:ℚ),(5111709/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_11_valid : cap_Hlawka330_advB3Span2Cap64p51_3_11.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_11) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_12_valid : cap_Hlawka330_advB3Span2Cap64p51_3_12.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_12) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_13 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(5111709/100000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_13_valid : cap_Hlawka330_advB3Span2Cap64p51_3_13.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_13) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p51_3_19 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p51_3_19_valid : cap_Hlawka330_advB3Span2Cap64p51_3_19.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p51_3_19) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p51_3 : ChartReplay 64 132 21 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1044020729846377474705058689402439669453316946102971049182184775725043418077013747363809207312527918096094011025991334864209218181845229416908284873205814615535206870750137869676457747624572690166543554595354891586699462094256002291207321987653463117455788559749369325575502215635600505466348991283422704078064631188010951137853066100582941966115566388824932281717955766739086069256360152616032600823620490996909521950688774402845121240978329685228138271670937137409089472987262209178053014804505628398428378126339636724174432398673507193486779771249542393857362577429264268108374101931059248073365414268818578092401660108345274717527703835214431932522093155404662328842504314937895459167554924908695809918646152976062133798733330301948227556309005558860520082822505968335782746795920677777510768296649613972743226933434141612204277421100718471181020149188355701223749324735137303560853293824121398361815226711749257174261157256205475056891925670763526765314381571195496499941996821931704431297676252552741103809402985872970403288442683453113102568505379330822806600745055124800487320296624669678137282631602111656890028875733305421574385756827964329444465540335547899389713891465444989459662057995528481736045124173848075107922772026694008706789844654358489156961777085242152822624427808490038277439910862447358735291070539327633407377217487867931647464324332935807853594852175367699746774676071634328281511344844034303547133385983664930084157868833426962150221401415058517494123068365929788977403198555788872575257981286011752346018952265373458894501324282100669477784880488724309588232635254006873045358862781835838125900016793286018231621887074615042705566333896935027289219725072021693433587689769533095566538111594096227758336510992269905910044692422753831657247873111980916477933246397863433588344281666153479244814003307918954936036753469659128267595614164441665353991599251281876241577769213542463622057701808446090167135749441894366266310195528654290310286061841827161398956475053277584616707350821402949058725417173934195213799175805658466882449562493216500821722492128549732300721799580546113318513698950422057495156624321710818132934738744184716535114528967707965038607145609228754939981547886940132480451276447789569555867357202354927200929711571387445749118493299444892679072389911851526085789805600181710224687217985764378539449314149033437595098500050642400707327315490361859717561044666430048081938566573767664869191270510214719757364334398569241481595716452761550453597650999722427925196673305169236828986480670120437575092507914835896751019942427815284615166803253372085935405247158840992407286885035648779897590497123994382341900794509561635159619714389369339512243919649586806481950886431222021821566805782852347240809492647791624636740904625312010625251400728440441793794308554745866733461937132474537013329930752921074232030584257536408130168924864948025675048101906816810325036425126675826092724658812668579473303430074856241360458913214918910825004246287944121147584023996214954922605052405459027704357143399274199189722211606121506802735374899546868715713388854276959927370340092240964330927543868430050735943162961613063360984642189805275113853322108361437891846278489867055604322182516299355715203782585108001902380139162363965532333027182316893740632970716407643938104440221711297743280379051053712916291170738100443277130877977351644402679547086206696989933778623135453651952938983457809 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p51_0_0,cap_Hlawka330_advB3Span2Cap64p51_3_1,cap_Hlawka330_advB3Span2Cap64p51_3_2,cap_Hlawka330_advB3Span2Cap64p51_3_3,cap_Hlawka330_advB3Span2Cap64p51_3_4,cap_Hlawka330_advB3Span2Cap64p51_3_5,cap_Hlawka330_advB3Span2Cap64p51_3_6,cap_Hlawka330_advB3Span2Cap64p51_3_7,cap_Hlawka330_advB3Span2Cap64p51_3_8,cap_Hlawka330_advB3Span2Cap64p51_3_9,cap_Hlawka330_advB3Span2Cap64p51_3_10,cap_Hlawka330_advB3Span2Cap64p51_3_11,cap_Hlawka330_advB3Span2Cap64p51_3_12,cap_Hlawka330_advB3Span2Cap64p51_3_13,cap_Hlawka330_advB3Span2Cap64p51_0_3,cap_Hlawka330_advB3Span2Cap64p51_0_5,cap_Hlawka330_advB3Span2Cap64p51_0_4,cap_Hlawka330_advB3Span2Cap64p51_0_1,cap_Hlawka330_advB3Span2Cap64p51_1_4,cap_Hlawka330_advB3Span2Cap64p51_3_19,cap_Hlawka330_advB3Span2Cap64p51_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p51_3_0 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3929982964660296696380261339092314290183810927898280282256674795508953125894688981149673998961905389241694055803465227524776162218447605659240984620870126637692181720445616704268681194299486295010908118680645781061520596083080976078141153698631810 (-3621140330952147/800000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_1 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3928890269842039496713198295942590424556862199450787262786808416796634602528098114376302686725460518833948475486919690626925389606960613232199041129084941058756039001843415450674790283584856637787548450918451780890683929645968309761271419954655362 (-90503338481217573/20000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_2 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3927350948291436416404638196850033371237566568158045763205739577585048638693016453449376714126975403040759536406238713143557463645939457347650194163434929124200180674474390807284153700325316058672418862916369808009975182023850788242195957897367808 (-45233939541554613729/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_3 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3926695737732612558229485044411987363333098819831898791020505904695838743688570066406071052783945053372989981632227841172086554426845393604383739776325418828802377705086266522159798145751072125243895498750205714080423567926386567378400321402441858 (-2261319637151680497/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_4 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3884127888954117334905614917160208324758643719059855106194406939961373860396719464610617846546234700638808416736997097870837570588053016591935951044493060012433730105880718855282351331646544963109142121835133810974886186307539272763015369013203200 (-1118402762755095445701/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_5 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3919512801513312250634047706348238070026726144274398732385131858614873179849028582417074281336499477989745213783457647261855146586467660829226659467619487918639365906635712937157571208867203265280327919380241839226273018083949291492876296114450562 (-564295773461393800437/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_6 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3912808764174336047982775696511791403762712284395916590756059404926045552092250609268814225548856885430802638304058398672830016291620881832216118066874900651252049046900778319803885197578341641947826514225103137118640441889381998257902394989351042 (-2253322321444174203/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_7 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3912626800311725678838530889779832423915517561314053222006495788668544710926897366326943369681538828298749392564395365483406644038852002191849003722097095978008616447616570282816741503707220667068833673749042549304856282659961175034717299101659266 (-2253217569844188902601/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_8 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3568159544979908010826470494272723739059537980886532427786926941170069373124747361751222711952212191391045478180809657546415421932585632725397428468741335040169727030029375593647172322857141759175616476979184188546144721543172027225386572121862272 (-41096890806698451/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_9 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3276118771718667370815733026376297027348175552422584707043051683970800766129739353919958891183145894464837831720408382310634583151912075558845241284230950584797759931510210930559722941806181338940083387834329596305795703079687852579494346752598146 (-1886663082997042503/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_10 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3757933658104287203704279590299869683011650806273730371891711059027414951964194675832015866030127202224416892230338715258496351901080722982598318009195190469136755941829682821839899296477666700758131789958081784901049854943192534131759776837415042 (-216413233330682247/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_11 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3888160631151714720682291873735721610758853752266125576074378708552555857667942774096287766549555032986947375087279825315546226065630548873858425050714598687458703533844566499379455538797194392293124268526460002841500202664145621461411567271670032 (-223912788777261213669/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_12 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3876715609504029694205140501138725237881440736436732885368423839567230005521977163267859084783890078239220488708766937111740629702026002180127916574737900486908941740218567373767764773741235863614404840215132824483704145783937778087030660176789634 (-1116268458170424801/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_13 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3798288898202978132440700774254633205821825667762683229071726530235674257890054825255183153829938716549082600595763436141028949546060913598680621552108834557246692232519234344008934849175602104807789768473414531159929342121367885478253614205341826 (-2187372273107457567/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_14 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3745217285736020758664887122862872811338952507465066098370434489203052753823239619200886469259134497784656232072710117274301098312071673323538120713624027688425302790563987165178892455025359807194194644551963957266319881336576574950194670423118096 (-4369952445880874331/1000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_15 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3868843315198868139385102312864214508319923207915779779534583191426730437612079159439583830323699044294182914218039532250801741503650333060314013441394077803001502547098747565063084792645551849241171049731245277139878938983395842898530796965954048 (-222800337854620497/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_16 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3760994953949195045277394390567631277867963586873985255557434064414552129694750326378316003074766086307194688853942902007291717021259892145231314061371445974153268656820206711845195502622401267436148760020478696785455866440934158071331140513431685 (-2165895236730510987/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_17 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3770430402747170341663109753305433402479755786520804773765421186624709953816988954163132080193557728125961515469362123245965659922380722754659355268867404085555268802402394844645619754447072785447759920382410533629627572192820249693309798232891522 (-219674543183466303/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_18 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3757743463411361487778187984341369490769892270337596567571058729613706624530351210036838518182665488875136100123704505219287804821908754433052197752427390145125822988837388283961708855734013266012175103804729515761887005006496897906946874136268930 (-2194821612486566643/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_19 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3779004479524461565928583490610545201500139101102941792740002405772845319900507080480751385742534071149261675893347493464027827262633779148682735657575951643281382395339791389220998892469103071350865382159709689885930061497286905578579381211959431 (-2176266660488055711/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_20 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 3249962260899921147544671763536740720767715223221675027019152467596096127232612065733642420764228653441719678509942471765534504873197949459857665694390976556998983537536192053853887970399334331960017740469348635466681319258512013756858936272585230 (-44522524067287038753/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_21 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 2827322017425608507502630710845356637935172885206548114667422464534467910670216840717911367031811837142790763037761618715533692704024887318592177088626937457844302771493142093757652272296254330370813500781933010459188777571383269179367350973592083 (-2210283514862184279/488281250000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_22 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 2240067980708163552835773614068732635769756745322909622704829122113933293138923952416392534437156274578448194722911183444534191487503966987649173599442779173949970629548432931062829000275247328780749180647464186711338762742249751121955812940960020 (-45230944649338139799/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_3_23 : ReplayLeaf 132 21 := (decodeReplayLeaf 16 2543776789443552023685334574685694995746172401159234821664047432233747342380100410949868661607140789989926827636023791943338136319599757160129955682482658567595041835358127118860870560443488075642981886909276043679312221005384959152414749226991746 (-278187163853945561373/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p51_3 : ChartTree 132 21 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.split 1 true
                      (.split 2 true
                        (.split 1 false
                          (.split 2 false
                            (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_0)
                            (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_1))
                          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_2))
                        (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_3))
                      (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_4))
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_5))
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_6))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_7))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_8))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_9))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_10))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_11))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_12)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_13)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_14))))
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_15)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_16))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_17)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_18)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_19)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_20))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_21)
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_22)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p51_3_23)))))

private def supportIndex_Hlawka330_advB3Span2Cap64p51_3 {n : ℕ} (start : ℕ) (h : start+n≤132)
    (j : Fin n) : Fin 132 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB3Span2Cap64p51_3_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB3Span2Cap64p51_3.support (supportIndex_Hlawka330_advB3Span2Cap64p51_3 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p51_3_through128 : ∀ j : Fin 64, ((model_Hlawka330_advB3Span2Cap64p51_3.support (supportIndex_Hlawka330_advB3Span2Cap64p51_3 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p51_3_through132 : ∀ j : Fin 4, ((model_Hlawka330_advB3Span2Cap64p51_3.support (supportIndex_Hlawka330_advB3Span2Cap64p51_3 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p51_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p51_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p51_3 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p51_3_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p51_3 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p51_3_through128 a
    rwa [hEq] at hValid
  by_cases ht132 : j.val<132
  · let a : Fin 4 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p51_3 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p51_3_through132 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_0.Valid model_Hlawka330_advB3Span2Cap64p51_3 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p51_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_1.Valid model_Hlawka330_advB3Span2Cap64p51_3 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p51_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_2.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p51_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_3.Valid model_Hlawka330_advB3Span2Cap64p51_3 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p51_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_4.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p51_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_5.Valid model_Hlawka330_advB3Span2Cap64p51_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p51_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_6_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_6.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p51_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_7_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_7.Valid model_Hlawka330_advB3Span2Cap64p51_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p51_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_8_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_8.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p51_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_9_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_9.Valid model_Hlawka330_advB3Span2Cap64p51_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p51_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_10_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_10.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p51_3_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_11_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_11.Valid model_Hlawka330_advB3Span2Cap64p51_3 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p51_3_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_12_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_12.Valid model_Hlawka330_advB3Span2Cap64p51_3 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p51_3_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_13_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_13.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p51_3_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_14_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_14.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p51_3_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_15_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_15.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p51_3_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_16_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_16.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p51_3_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_17_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_17.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p51_3_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_18_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_18.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p51_3_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_19_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_19.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p51_3_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_20_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_20.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p51_3_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_21_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_21.Valid model_Hlawka330_advB3Span2Cap64p51_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p51_3_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_22_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_22.Valid model_Hlawka330_advB3Span2Cap64p51_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p51_3_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_3_23_valid : leaf_Hlawka330_advB3Span2Cap64p51_3_23.Valid model_Hlawka330_advB3Span2Cap64p51_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p51_3_23 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p51_3 : tree_Hlawka330_advB3Span2Cap64p51_3.Valid model_Hlawka330_advB3Span2Cap64p51_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p51_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p51_3_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_3_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_3_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_3_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_3_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_3_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_3_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_3_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_3_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_3_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_3_11_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p51_3_12_valid,⟨leaf_Hlawka330_advB3Span2Cap64p51_3_13_valid,leaf_Hlawka330_advB3Span2Cap64p51_3_14_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p51_3_15_valid,leaf_Hlawka330_advB3Span2Cap64p51_3_16_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p51_3_17_valid,leaf_Hlawka330_advB3Span2Cap64p51_3_18_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p51_3_19_valid,leaf_Hlawka330_advB3Span2Cap64p51_3_20_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p51_3_21_valid,⟨leaf_Hlawka330_advB3Span2Cap64p51_3_22_valid,leaf_Hlawka330_advB3Span2Cap64p51_3_23_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p51_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p51_3.orders model_Hlawka330_advB3Span2Cap64p51_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p51_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p51_3.orders model_Hlawka330_advB3Span2Cap64p51_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p51_3.orders model_Hlawka330_advB3Span2Cap64p51_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p51_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_8_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_10_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_11_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_12_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_13_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_1_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_19_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p51_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p51_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p51_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p51_3.signs i (model_Hlawka330_advB3Span2Cap64p51_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p51_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p51_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p51_3 valid_Hlawka330_advB3Span2Cap64p51_3
private def model_Hlawka330_advB3Span2Cap64p51_4 : ChartReplay 64 55 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 13789705273910344566304735545889981196223708413843256198857591779784682360976321759565387029944275141976074485573773907654186820498106926914808357833710867300103500752604086151717255766806048129328908603636251212936473174958598198796790425351266882666576445116145939980540729773936276135396451422790265214649805585437537089439606728097344682729046775125909263600525522586873101850623554664395668062074356884322447509961462076781153759905191876316246450434617754309748444030170237117705336269580981336676336493445429552974405607507075391118144739835470119835065288875354374353115265084507384363832623531611530726474903211070312791167818392156072564913922224879226056572566115599877614599922442340623024397066843924648067596146904569670590107027128183227495362500389956437307998108677487695724916075187321551081150191038232439203839811520334388943459504670485730672875194718179113334863795672798845476375555384236871795465347935518662080016869910005249812833221554223400224129322690109243544402648249891039727825951250097238019244121817761595017392849924205504417715951533397783240281904352860659103937337599955503855915209459865686245180809504020789125771132494835890242906785329745799373148139824377660406180330000971931021036925471769556960601646716938382672250760943080663357136312047059911124291204575378256483210275458952496191665609106808006610224164989404363622024499112323073352002931393666185326697833078117147097177 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p51_1_4,cap_Hlawka330_advB3Span2Cap64p51_3_6,cap_Hlawka330_advB3Span2Cap64p51_3_8,cap_Hlawka330_advB3Span2Cap64p51_3_9,cap_Hlawka330_advB3Span2Cap64p51_3_10,cap_Hlawka330_advB3Span2Cap64p51_3_13,cap_Hlawka330_advB3Span2Cap64p51_3_11,cap_Hlawka330_advB3Span2Cap64p51_0_0,cap_Hlawka330_advB3Span2Cap64p51_0_2,cap_Hlawka330_advB3Span2Cap64p51_0_1,cap_Hlawka330_advB3Span2Cap64p51_0_3,cap_Hlawka330_advB3Span2Cap64p51_0_4,cap_Hlawka330_advB3Span2Cap64p51_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p51_4_0 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3927772986720561275766113983576774161951494560255786023545419588765307535055227421823148999268530453242649937915791722112051562485737600492942808155629250424977712786829667628571285272167379361883252565490663876293512647506285897731369711612952832 (-35342813004005601/7812500000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_4_1 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3869249100342812334824615512943505019885399493082150765777810471885825360205832454852909563839971329632369341496306644486356840517404421909030799935494918768020610650774595538967521274745631890725711807280918116610483115285452583440942163954364546 (-1114118526866659461/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_4_2 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3916094792943177021841328064209803943887316248087647960687300574755970898574000491341134472337572663148534086176171665058642557013869813959074479947242072619897024000193993191307358685784943878765179151586743806895461391495996010594706533792055552 (-2255214716549892003/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_4_3 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3800931124968938901954752472214676643843221954276246344468987367781892754928071273106568236754392257529791208757993587008870520693200397152507905747528496120368470987805132583037374550760589087866183397172556410752479150740612567021643282620395650 (-2188893871720484823/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_4_4 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3901626634205052858546241962560532024228908502138950309987070593560009385884908151367697185246559710968023474620834484258684944509353904894583064389807755181058329354253832822915620562307983103183153249211233074050111497286628160916883837697900672 (-2246882736697761921/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_4_5 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3495163592824329382164289925195152817921726470365864019648797209627709836542484656067773717144630303150483188224038023272777088950474259615278257306096950540736121506895445983773508551837678018289066003816544272781043312574233880432593743153131648 (-2012807392554915081/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_4_6 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3712404872307485441506671902499700131738024210832544052651353700493273127025942465620248829826169395492479758983994024629693544814922635382553862292002723666242912374104382652641513450925271005155070839792281946345494858802084488014814710000529536 (-1068956532147629271/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_4_7 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3910643769285091827669364322699589709467963632853738775626583455071867172186490037585205700039062582027569531350825952436427318967289015346348313617909116584267945283776363923964874822886907958414416393269584849390217540297229881654751679730385408 (-2252075586410563137/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_4_8 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3858240599218098604981804411958932553672924708354335686979491244622713180524878518470967909505547614367178466668166147455123124534321953305812027999619559590638259380246948636676828784916089561308236241465008523633857789394816433760953740945371266 (-2221897460748541569/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_4_9 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3847385670800791813395212159601254374767969494177307254828291546957587212310353369841479945283430431553534501424398222815055850834675740147250816942922027181298327960030896391806987663091776308303011091453993438572091760367346896848423061810020872 (-2215646291331696483/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p51_4_10 : ReplayLeaf 55 13 := (decodeReplayLeaf 16 3841394902630682790437738812632633752221807416059949696166470021741509338215375757218394419733557265870073969468623045033910531399294697450140401374029527435994422260278348449865361225580831532194462767899020490816748832251484800584120962273747072 (-1106098135501961379/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p51_4 : ChartTree 55 13 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 1 false
              (.split 2 true
                (.split 2 false
                  (.split 1 true
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_0)
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_1))
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_2))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_3))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_4))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_5))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_6))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_7))
      (.split 2 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_8)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_9)))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p51_4_10)

private theorem support_Hlawka330_advB3Span2Cap64p51_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p51_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_0.Valid model_Hlawka330_advB3Span2Cap64p51_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p51_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_1_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_1.Valid model_Hlawka330_advB3Span2Cap64p51_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p51_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_2_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_2.Valid model_Hlawka330_advB3Span2Cap64p51_4 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p51_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_3_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_3.Valid model_Hlawka330_advB3Span2Cap64p51_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p51_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_4_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_4.Valid model_Hlawka330_advB3Span2Cap64p51_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p51_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_5_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_5.Valid model_Hlawka330_advB3Span2Cap64p51_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p51_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_6_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_6.Valid model_Hlawka330_advB3Span2Cap64p51_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p51_4_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_7_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_7.Valid model_Hlawka330_advB3Span2Cap64p51_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p51_4_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_8_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_8.Valid model_Hlawka330_advB3Span2Cap64p51_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p51_4_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_9_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_9.Valid model_Hlawka330_advB3Span2Cap64p51_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p51_4_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p51_4_10_valid : leaf_Hlawka330_advB3Span2Cap64p51_4_10.Valid model_Hlawka330_advB3Span2Cap64p51_4 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p51_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p51_4_10 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p51_4 : tree_Hlawka330_advB3Span2Cap64p51_4.Valid model_Hlawka330_advB3Span2Cap64p51_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p51_4_0_valid,leaf_Hlawka330_advB3Span2Cap64p51_4_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_4_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_4_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_4_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_4_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_4_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p51_4_7_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p51_4_8_valid,leaf_Hlawka330_advB3Span2Cap64p51_4_9_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p51_4_10_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p51_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p51_4.orders model_Hlawka330_advB3Span2Cap64p51_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p51_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p51_4.orders model_Hlawka330_advB3Span2Cap64p51_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p51_4.orders model_Hlawka330_advB3Span2Cap64p51_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p51_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p51_1_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_8_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_10_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_13_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_3_11_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p51_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p51_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p51_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p51_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p51_4.signs i (model_Hlawka330_advB3Span2Cap64p51_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p51_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p51_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p51_4 valid_Hlawka330_advB3Span2Cap64p51_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p51_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p51_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p51_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p51_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p51_4 p ha hb X h

#print axioms solution
