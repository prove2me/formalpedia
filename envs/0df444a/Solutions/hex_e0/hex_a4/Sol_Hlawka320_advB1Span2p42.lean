-- Prove2me | solution 1 for Hlawka320.advB1Span2p42
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:41:33.58017+00:00
-- url     : https://prove2.me/submissions/a08339bf-bca8-457e-8662-906f0a8ab983

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225701506607, 10225701506610), (10452934532226, 10452934532229), (10681686027537, 10681686027540),
  (10911943248178, 10911943248181), (11143693743223, 11143693743226), (11376925344253, 11376925344256), (11611626154994, 11611626154997),
  (11847784541467, 11847784541470), (12085389122630, 12085389122633), (12324428761483, 12324428761486), (12564892556591, 12564892556594),
  (12806769834023, 12806769834026), (13050050139661, 13050050139664), (13294723231870, 13294723231873), (13540779074502, 13540779074505),
  (13788207830218, 13788207830221), (14036999854103, 14036999854106), (14287145687573, 14287145687576), (14538636052532, 14538636052535),
  (14791461845797, 14791461845800), (15045614133744, 15045614133747), (15301084147195, 15301084147198), (15557863276501, 15557863276504),
  (15815943066841, 15815943066844), (16075315213700, 16075315213703), (16335971558540, 16335971558543), (16597904084630, 16597904084633),
  (16861104913051, 16861104913054), (17125566298847, 17125566298850), (17391280627332, 17391280627335), (17658240410529, 17658240410532),
  (17926438283750, 17926438283753), (18195867002297, 18195867002300), (18466519438290, 18466519438293), (18738388577606, 18738388577609),
  (19011467516930, 19011467516933), (19285749460913, 19285749460916), (19561227719428, 19561227719431), (19837895704921, 19837895704924),
  (20115746929860, 20115746929863), (20394775004261, 20394775004264), (20674973633309, 20674973633312), (20956336615054, 20956336615057),
  (21238857838180, 21238857838183), (21522531279856, 21522531279859), (21807351003652, 21807351003655), (22093311157522, 22093311157525),
  (22380405971857, 22380405971860), (22668629757593, 22668629757596), (22957976904383, 22957976904386), (23248441878828, 23248441878831),
  (23540019222758, 23540019222761), (23832703551568, 23832703551571), (24126489552607, 24126489552610), (24421371983613, 24421371983616),
  (24717345671194, 24717345671197), (25014405509358, 25014405509361), (25312546458081, 25312546458084), (25611763541925, 25611763541928),
  (25912051848687, 25912051848690), (26213406528089, 26213406528092), (26515822790515, 26515822790518), (26819295905769, 26819295905772),
  (27123821201876, 27123821201879)
]

def supportGridAdverse375BLower320B1Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B1Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span2N64 : supportGridAdverse375BLower320B1Span2N64.Valid (131/91:ℚ) (131/91:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_adv320B1Span2p42_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p42_0_0_valid : cap_adv320B1Span2p42_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p42_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p42_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p42_0_1_valid : cap_adv320B1Span2p42_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p42_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p42_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p42_0_2_valid : cap_adv320B1Span2p42_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p42_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p42_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p42_0_3_valid : cap_adv320B1Span2p42_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p42_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p42_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p42_0_4_valid : cap_adv320B1Span2p42_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p42_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p42_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p42_0_5_valid : cap_adv320B1Span2p42_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p42_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p42_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p42_0_6_valid : cap_adv320B1Span2p42_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p42_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p42_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p42_0_7_valid : cap_adv320B1Span2p42_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p42_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p42_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p42_0_8_valid : cap_adv320B1Span2p42_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p42_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p42_0 : ChartReplay 64 46 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 423879443385298145643404681382333540775290009266264881937246067484614128961871023681520241098416888342392955552312563747066087557396155387998329046610223998216241658367663216831738516241964315664786782547943467810896411657810845016694971717885963652140417895394455838128620353654985790487758720821416577638006336055670683298645878850777184109432205092002092183590524287399036418559949964461403758904230862314436531492094275310254983300281415547674989037210652297550466324928367229359120186319072696305642597988330985535081697774550442323516893461385013545987682739167523384668954338294677553936071750291957892504946057624588670179162318580527797896176551287316540452760623800004010628551160298950569198938535466801151766160934343692319947099450576331343101841092584989633662669207258320264486977933551457464310819804350964727464647014324017159910732441627982715951783893888190881465517744459663120141949002057622862907685255506827796867452261923511014889982563083962466854924902373168029009517638932651409264920795317076072450299252267556524161139638396830855461431941081339677890801027691889067889102876592450364157585906747164738309892228448212520897079286747812822502823404402528955325921 j.val
  caps := ![cap_adv320B1Span2p42_0_0,cap_adv320B1Span2p42_0_1,cap_adv320B1Span2p42_0_2,cap_adv320B1Span2p42_0_3,cap_adv320B1Span2p42_0_4,cap_adv320B1Span2p42_0_5,cap_adv320B1Span2p42_0_6,cap_adv320B1Span2p42_0_7,cap_adv320B1Span2p42_0_8]
  extra := asRow 0 0

private def leaf_adv320B1Span2p42_0_0 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3547394722909567178601122178178335571255936539700379436524079380197332139747759680355328405816086680145264469195116249036270425460523890900617474153786030478238968409546464935593104195744158462533152425929733969432279387692188951322904253693153410 (-255360796921212753/62500000000000000:ℚ) true)
private def leaf_adv320B1Span2p42_0_1 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3525315338259488325677319317852860065712735311579219388370414483123848923713862579479016929638694586709405239461838462721505641639620591931502650992115270995921626363786604272896935561284970918696669708538027944772568408966312661323435469581959298 (-6344285129413181781/1562500000000000000:ℚ) true)
private def leaf_adv320B1Span2p42_0_2 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3457038490990259640773212404100857871063634185969223162110737446678970546526002363469670892814493702664233890719811989232945346628093274585775616907150955785768944721156304283804784414443443478812155817596751227662340007743861489182014713231487104 (-1990851728611270353/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p42_0_3 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3505151080285939399907878277041618209071614309023676711417899114917466990157330179214092106739768682245446145298855591051735626181507864884583602400665344209645562645251760179487909216860589435058490549742690325734427011741656977799065934579605632 (-2018559019947520647/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p42_0_4 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3252986648243065112330996786253477090020057124574718817346594636897979612475760918025963956456491286089790032809092771326100900953588212775869806247911097939172303929257602703954880668653573403742844087620561804446892119200068311451460590929793152 (-936670805930758041/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p42_0_5 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3083987020600568425203298417190169402236367664818023651551206745039147336937521537010183200706847963007717502316648739978088688227519671531606352017782606241921017676773296803033195990394930514251833678422571795393011908349958314756301338753110146 (-444004385346008217/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p42_0_6 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3444602357556693628382378511641902117680423439303350996235559042963923819488746641223294392385967046050302547058744338350714879261757278729414512558754978391752913228157199071700996951377442050295896800396343229979613993331355321741075139113177222 (-7934759834931129/2000000000000000:ℚ) true)
private def leaf_adv320B1Span2p42_0_7 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3509166475227239269351669228225308331802210041493446713424919038697655573523023320500490289366772985723015168490861559716023290585307858280610937590225109012253117038496018335267993245349359129447963484034932314246615157553211444448880769067167874 (-404174292549570723/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p42_0_8 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3463461429845799633599521099686932125948725211120168217804490642549201719684354630615046125514745909173556403894114788993091792232253890242203100268904636380680555388500309806987270256712583305673978031438805577332938088499771209430986452222218503 (-797820235832487/200000000000000:ℚ) true)
private def leaf_adv320B1Span2p42_0_9 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3539430430842776819470008972804584844450728512621793148346165061262343979389902140283199507474498145087824487684149086549637257085420298919247528179994364341664989441745433705684199532391032921369543132168932248588062420942116742910963181919236230 (-2038299948916583433/500000000000000000:ℚ) true)

private def tree_adv320B1Span2p42_0 : ChartTree 46 9 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.leaf leaf_adv320B1Span2p42_0_0)
                    (.leaf leaf_adv320B1Span2p42_0_1))
                  (.leaf leaf_adv320B1Span2p42_0_2))
                (.leaf leaf_adv320B1Span2p42_0_3))
              (.leaf leaf_adv320B1Span2p42_0_4))
            (.leaf leaf_adv320B1Span2p42_0_5))
          (.leaf leaf_adv320B1Span2p42_0_6))
        (.leaf leaf_adv320B1Span2p42_0_7))
      (.leaf leaf_adv320B1Span2p42_0_8))
    (.leaf leaf_adv320B1Span2p42_0_9)

private theorem support_adv320B1Span2p42_0 : ∀ j, ((model_adv320B1Span2p42_0.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span2p42_0_0_valid : leaf_adv320B1Span2p42_0_0.Valid model_adv320B1Span2p42_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p42_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv320B1Span2p42_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p42_0_1_valid : leaf_adv320B1Span2p42_0_1.Valid model_adv320B1Span2p42_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p42_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span2p42_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p42_0_2_valid : leaf_adv320B1Span2p42_0_2.Valid model_adv320B1Span2p42_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p42_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span2p42_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p42_0_3_valid : leaf_adv320B1Span2p42_0_3.Valid model_adv320B1Span2p42_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p42_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv320B1Span2p42_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p42_0_4_valid : leaf_adv320B1Span2p42_0_4.Valid model_adv320B1Span2p42_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p42_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span2p42_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p42_0_5_valid : leaf_adv320B1Span2p42_0_5.Valid model_adv320B1Span2p42_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p42_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span2p42_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p42_0_6_valid : leaf_adv320B1Span2p42_0_6.Valid model_adv320B1Span2p42_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span2p42_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p42_0_7_valid : leaf_adv320B1Span2p42_0_7.Valid model_adv320B1Span2p42_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p42_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span2p42_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p42_0_8_valid : leaf_adv320B1Span2p42_0_8.Valid model_adv320B1Span2p42_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p42_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span2p42_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p42_0_9_valid : leaf_adv320B1Span2p42_0_9.Valid model_adv320B1Span2p42_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p42_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span2p42_0_9 (by decide +kernel)

private theorem valid_adv320B1Span2p42_0 : tree_adv320B1Span2p42_0.Valid model_adv320B1Span2p42_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p42_0_0_valid,leaf_adv320B1Span2p42_0_1_valid⟩,leaf_adv320B1Span2p42_0_2_valid⟩,leaf_adv320B1Span2p42_0_3_valid⟩,leaf_adv320B1Span2p42_0_4_valid⟩,leaf_adv320B1Span2p42_0_5_valid⟩,leaf_adv320B1Span2p42_0_6_valid⟩,leaf_adv320B1Span2p42_0_7_valid⟩,leaf_adv320B1Span2p42_0_8_valid⟩,leaf_adv320B1Span2p42_0_9_valid⟩

theorem middlePrimal_replay_adv320B1Span2p42_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p42_0.orders model_adv320B1Span2p42_0.signs := by
    simpa only [model_adv320B1Span2p42_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p42_0.orders model_adv320B1Span2p42_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p42_0.orders model_adv320B1Span2p42_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p42_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p42_0_0_valid
    · exact cap_adv320B1Span2p42_0_1_valid
    · exact cap_adv320B1Span2p42_0_2_valid
    · exact cap_adv320B1Span2p42_0_3_valid
    · exact cap_adv320B1Span2p42_0_4_valid
    · exact cap_adv320B1Span2p42_0_5_valid
    · exact cap_adv320B1Span2p42_0_6_valid
    · exact cap_adv320B1Span2p42_0_7_valid
    · exact cap_adv320B1Span2p42_0_8_valid
  have hExtra : model_adv320B1Span2p42_0.extra.eval (chartPoint p X)≤model_adv320B1Span2p42_0.extra.bound := by
    simp only [model_adv320B1Span2p42_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p42_0.signs i (model_adv320B1Span2p42_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p42_0 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p42_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p42_0 valid_adv320B1Span2p42_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(131/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span2p42_0 p ha hb X h

#print axioms solution
