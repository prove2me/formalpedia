-- Prove2me | solution 1 for Hlawka320.b1r56p29
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:59:45.361627+00:00
-- url     : https://prove2.me/submissions/4842c03a-fac2-4568-bfb3-ddb8c173354b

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

def gridExponentsRelative131d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112658485604, 10112658485607), (10225701506607, 10225701506610), (10339127402409, 10339127402412),
  (10452934532226, 10452934532229), (10567121274702, 10567121274705), (10681686027537, 10681686027540), (10796627207121, 10796627207124),
  (10911943248178, 10911943248181), (11027632603423, 11027632603426), (11143693743223, 11143693743226), (11260125155267, 11260125155270),
  (11376925344253, 11376925344256), (11494092831569, 11494092831572), (11611626154994, 11611626154997), (11729523868401, 11729523868404),
  (11847784541467, 11847784541470), (11966406759393, 11966406759396), (12085389122630, 12085389122633), (12204730246610, 12204730246613),
  (12324428761483, 12324428761486), (12444483311866, 12444483311869), (12564892556591, 12564892556594), (12685655168463, 12685655168466),
  (12806769834023, 12806769834026), (12928235253315, 12928235253318), (13050050139661, 13050050139664), (13172213219439, 13172213219442),
  (13294723231870, 13294723231873), (13417578928800, 13417578928803), (13540779074502, 13540779074505), (13664322445469, 13664322445472),
  (13788207830218, 13788207830221), (13912434029098, 13912434029101), (14036999854103, 14036999854106), (14161904128685, 14161904128688),
  (14287145687573, 14287145687576), (14412723376601, 14412723376604), (14538636052532, 14538636052535), (14664882582891, 14664882582894),
  (14791461845797, 14791461845800), (14918372729805, 14918372729808), (15045614133744, 15045614133747), (15173184966568, 15173184966571),
  (15301084147195, 15301084147198), (15429310604367, 15429310604370), (15557863276501, 15557863276504), (15686741111545, 15686741111548),
  (15815943066841, 15815943066844), (15945468108986, 15945468108989), (16075315213700, 16075315213703), (16205483365694, 16205483365697),
  (16335971558540, 16335971558543), (16466778794546, 16466778794549), (16597904084630, 16597904084633), (16729346448205, 16729346448208),
  (16861104913051, 16861104913054), (16993178515206, 16993178515209), (17125566298847, 17125566298850), (17258267316181, 17258267316184),
  (17391280627332, 17391280627335), (17524605300235, 17524605300238), (17658240410529, 17658240410532), (17792185041455, 17792185041458),
  (17926438283750, 17926438283753), (18060999235552, 18060999235555), (18195867002297, 18195867002300), (18331040696627, 18331040696630),
  (18466519438290, 18466519438293), (18602302354053, 18602302354056), (18738388577606, 18738388577609), (18874777249474, 18874777249477),
  (19011467516930, 19011467516933), (19148458533907, 19148458533910), (19285749460913, 19285749460916), (19423339464950, 19423339464953),
  (19561227719428, 19561227719431), (19699413404088, 19699413404091), (19837895704921, 19837895704924), (19976673814092, 19976673814095),
  (20115746929860, 20115746929863), (20255114256507, 20255114256510), (20394775004261, 20394775004264), (20534728389226, 20534728389229),
  (20674973633309, 20674973633312), (20815509964150, 20815509964153), (20956336615054, 20956336615057), (21097452824920, 21097452824923),
  (21238857838180, 21238857838183), (21380550904727, 21380550904730), (21522531279856, 21522531279859), (21664798224196, 21664798224199),
  (21807351003652, 21807351003655), (21950188889338, 21950188889341), (22093311157522, 22093311157525), (22236717089564, 22236717089567),
  (22380405971857, 22380405971860), (22524377095771, 22524377095774), (22668629757593, 22668629757596), (22813163258477, 22813163258480),
  (22957976904383, 22957976904386), (23103070006028, 23103070006031), (23248441878828, 23248441878831), (23394091842850, 23394091842853),
  (23540019222758, 23540019222761), (23686223347761, 23686223347764), (23832703551568, 23832703551571), (23979459172332, 23979459172335),
  (24126489552607, 24126489552610), (24273794039298, 24273794039301), (24421371983613, 24421371983616), (24569222741019, 24569222741022),
  (24717345671194, 24717345671197), (24865740137984, 24865740137987), (25014405509358, 25014405509361), (25163341157362, 25163341157365),
  (25312546458081, 25312546458084), (25462020791593, 25462020791596), (25611763541925, 25611763541928), (25761774097020, 25761774097023),
  (25912051848687, 25912051848690), (26062596192566, 26062596192569), (26213406528089, 26213406528092), (26364482258440, 26364482258443),
  (26515822790515, 26515822790518), (26667427534888, 26667427534891), (26819295905769, 26819295905772), (26971427320972, 26971427320975),
  (27123821201876, 27123821201879)
]

def supportGridRelative131d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative131d40n128[i.val]!⟩

theorem supportGridValidRelative131d40n128 : supportGridRelative131d40n128.Valid (131/91:ℚ) (131/91:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (261/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (94686116337/400000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (163658786211/1000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (494686116337/400000000000 : ℝ) ^ (261/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(494686116337/400000000000:ℚ)) (y:=(2:ℚ)) (p:=(261/80:ℚ)) ⟨494686116337, 400000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2800748154107/2000000000000 : ℝ) ^ (261/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2800748154107/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(261/80:ℚ)) ⟨2800748154107, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (261/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(402229907/339300000:ℚ),(127573073/56550000:ℚ),(71317/100000:ℚ),(94686116337/400000000000:ℚ),(163658786211/1000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560290_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001107/10000000000000:ℚ),(1326357/100000000:ℚ),(1326357/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560290_0_valid : cap_relativeHlawka320Band1BoxCap560290_0.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560290_0) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560290_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(69339/25000000:ℚ),(1326357/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560290_1_valid : cap_relativeHlawka320Band1BoxCap560290_1.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560290_1) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560290_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493443744743/2500000000000:ℚ),(1187679/50000000:ℚ),(1325323/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560290_2_valid : cap_relativeHlawka320Band1BoxCap560290_2.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560290_2) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560290_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973774979041/10000000000000:ℚ),(1187679/50000000:ℚ),(277139/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560290_3_valid : cap_relativeHlawka320Band1BoxCap560290_3.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560290_3) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560290_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9947593516541/10000000000000:ℚ),(2373507/100000000:ℚ),(2373507/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560290_4_valid : cap_relativeHlawka320Band1BoxCap560290_4.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560290_4) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560290 : ChartReplay 128 69 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n128 (by decide) (131/91:ℚ) 11974453002180014929123536521889041556248207407195554997240125185577032642851624222758818552182823313542075056485099089747360221171047808933461849992703323187381443588959527399632157396368915229946163488926795752382182253951970009930049974802563458251710698654563585731506678216217219287999419513019525162550681957505353015214585228666749708165169687237303654293253050275398356275782826863579850871286296859971311573321296448145693184396431024489351120994452953263918070864443225371296546252868142526978173385572137885578921957449533814649888781975109130512704623008259418406829787873935384117030209276867700881901974028390585101677298364856489964334629583671867421677152808676049919977927204311951504298906491610456648236912108700677467479456955229834549452807751530784170643824588490078772710659590252447000167080163979329689908031208991306674949418352364038716932180485342218043589145960419676856403972164372585001164355971248904722310616093922798369819448537260260780312160407413814734827196644711373979048301054866792626599166467691820350820624423293764605881287153374843851912253470125538173894629700350838860555661304651697066639924725765040599092989563077140821468804106905685964400232502549989744735350413378026360483728206029592799403703286934351914575607185206578564197578003236442943730670854798609007841579554883422413788771866443314119459004688745514193665717394292538140785083386138737397406684765284331824742562490151149469470906942964759177348000422920660847049949491541493288980181349116498740539917572976739910390841209673231606517551047176807844107481194418230883601408504522804827149618810984097775061829388306143855070191647635996019107917049403630149468078511002992220145734939990761140384965979458124894305895426971963181770860847720283588912478769171118744909264 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560290_0,cap_relativeHlawka320Band1BoxCap560290_1,cap_relativeHlawka320Band1BoxCap560290_2,cap_relativeHlawka320Band1BoxCap560290_3,cap_relativeHlawka320Band1BoxCap560290_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560290_0 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3561308759229546005890994565641502712198700090022307181405351354884170662963839515536215932096329687344826438220382876143442901562999705387915516685902852303801371053657240978565847725706374151124776934763618004267288213883256857408099828344443136 (-193297259351149054962577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560290_1 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3569099083841659768390929692751692324350690414830534529004520932018300580317177905531522636373025437146584571641175282865192167079814272501686697159146403864110570590721520501464752344570740592950837975364486476047175759975953065638986084313206913 (-48430022753581728898399/11781250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560290_2 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3570188236277248872922489291152970342547601508303361424700508845352149207624346528347851449978747614716725223757904423878430961220187842694782463777045020674117355022101210526324824910516229447796936117736411549765734590447856456785407742339862786 (-48444801618733219029649/11781250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560290_3 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3570763326475153432729444061346371256865549413757787538773473666368219095559854046865648148796163053663542032788963047798621857933740089231682470513431498188621282865681002831579254683778623876788360035521852944949197671115311092761437944741515520 (-12113151319471138524619/2945312500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560290_4 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3570158334400026831408919187304965789711179056919427316124047859132049636970448086261934160654351585898795126207943186256353083258365096362536860174896335388367776995677218642177399949066175718846725537577206895671996367690171955880931741394948353 (-775110338742762605325049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560290_5 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3568795194293267932371012990473561749307683125714680024716680919739201741028082236574080571266802065510170359499405347110198234490117115869189638270143319021416658610705625417537822556613167265228048874911788053133273796483682802881156809767407873 (-774814398002228519824741/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560290_6 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3570463995139752755927620784961407012911200729654365012173518389950229090879896760798949312291270296045725846064877556682193063001346818173214338178391709394825658728909785005977868165212339523571752939302404735739331530020625887625087870738444417 (-775176708646057024237549/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560290_7 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3570317168587572177274994323157202005434828645005516304061669162980029947456890483663474780722547519014707871812720572485052239353392990081300396025541960238370041474981647133646316096381321958483156620192200298425541375471001934593547747813642498 (-775144825395487848225049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560290_8 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3569064988408485372826911595131589843241252840730062534565694576859126602527449755239602233721411870843916375242088342611510848491125883789163812926195126886121186665650279951419323566141466953073708929467054586988029832326185081872481498779767042 (-774872967871810138125049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560290_9 : ReplayLeaf 69 5 := (decodeReplayLeaf 16 3570752230482386015295859254083782140635933448614404682467744078722725892687765627477270930371447095905920124908980113819400734079110023588120559833868794048487367020785018514306513161598310323098143363077384131357494074132279468099704890539004162 (-775239286126810372462759/188500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560290 : ChartTree 69 5 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560290_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band1BoxCap560290_1)
        (.leaf leaf_relativeHlawka320Band1BoxCap560290_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560290_3)
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560290_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560290_5))
          (.leaf leaf_relativeHlawka320Band1BoxCap560290_6))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560290_7)
            (.leaf leaf_relativeHlawka320Band1BoxCap560290_8))
          (.leaf leaf_relativeHlawka320Band1BoxCap560290_9))))

private def supportIndex_relativeHlawka320Band1BoxCap560290 {n : ℕ} (start : ℕ) (h : start+n≤69)
    (j : Fin n) : Fin 69 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560290_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560290.support (supportIndex_relativeHlawka320Band1BoxCap560290 0 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560290_through69 : ∀ j : Fin 5, ((model_relativeHlawka320Band1BoxCap560290.support (supportIndex_relativeHlawka320Band1BoxCap560290 64 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560290 : ∀ j, ((model_relativeHlawka320Band1BoxCap560290.support j).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560290 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560290_through64 a
    rwa [hEq] at hValid
  by_cases ht69 : j.val<69
  · let a : Fin 5 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560290 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560290_through69 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560290_0_valid : leaf_relativeHlawka320Band1BoxCap560290_0.Valid model_relativeHlawka320Band1BoxCap560290 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560290) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560290_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560290_1_valid : leaf_relativeHlawka320Band1BoxCap560290_1.Valid model_relativeHlawka320Band1BoxCap560290 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560290) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560290_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560290_2_valid : leaf_relativeHlawka320Band1BoxCap560290_2.Valid model_relativeHlawka320Band1BoxCap560290 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560290) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560290_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560290_3_valid : leaf_relativeHlawka320Band1BoxCap560290_3.Valid model_relativeHlawka320Band1BoxCap560290 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560290) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560290_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560290_4_valid : leaf_relativeHlawka320Band1BoxCap560290_4.Valid model_relativeHlawka320Band1BoxCap560290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560290_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560290_5_valid : leaf_relativeHlawka320Band1BoxCap560290_5.Valid model_relativeHlawka320Band1BoxCap560290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560290_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560290_6_valid : leaf_relativeHlawka320Band1BoxCap560290_6.Valid model_relativeHlawka320Band1BoxCap560290 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560290) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560290_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560290_7_valid : leaf_relativeHlawka320Band1BoxCap560290_7.Valid model_relativeHlawka320Band1BoxCap560290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560290_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560290_8_valid : leaf_relativeHlawka320Band1BoxCap560290_8.Valid model_relativeHlawka320Band1BoxCap560290 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560290) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560290_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560290_9_valid : leaf_relativeHlawka320Band1BoxCap560290_9.Valid model_relativeHlawka320Band1BoxCap560290 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560290) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560290_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560290 : tree_relativeHlawka320Band1BoxCap560290.Valid model_relativeHlawka320Band1BoxCap560290 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band1BoxCap560290_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560290_1_valid,leaf_relativeHlawka320Band1BoxCap560290_2_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560290_3_valid,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560290_4_valid,leaf_relativeHlawka320Band1BoxCap560290_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560290_6_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560290_7_valid,leaf_relativeHlawka320Band1BoxCap560290_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560290_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560290 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560290.orders model_relativeHlawka320Band1BoxCap560290.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560290,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560290.orders model_relativeHlawka320Band1BoxCap560290.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560290.orders model_relativeHlawka320Band1BoxCap560290.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560290.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560290_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560290.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560290.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560290,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560290.signs i (model_relativeHlawka320Band1BoxCap560290.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560290 p (261/80 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n128,support_relativeHlawka320Band1BoxCap560290,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560290 valid_relativeHlawka320Band1BoxCap560290
private def cap_relativeHlawka320Band1BoxCap560291_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(69339/25000000:ℚ),(69339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560291_1_valid : cap_relativeHlawka320Band1BoxCap560291_1.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560291_1) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560291_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(1326357/100000000:ℚ),(69339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560291_2_valid : cap_relativeHlawka320Band1BoxCap560291_2.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560291_2) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560291_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973774979041/10000000000000:ℚ),(277139/100000000:ℚ),(1187679/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560291_3_valid : cap_relativeHlawka320Band1BoxCap560291_3.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560291_3) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560291_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493443744743/2500000000000:ℚ),(1325323/100000000:ℚ),(1187679/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560291_7_valid : cap_relativeHlawka320Band1BoxCap560291_7.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560291_7) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560291 : ChartReplay 128 47 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n128 (by decide) (131/91:ℚ) 32076921836920208565207166278080470768689542031453641606336009976451243936458837834838613597258696843578180559533122510095531623788700815465542379185454551307288757070477126766010971998452503156199897764152806099413588595009604112115813459268587020720019452278620603370786112080411171028267719556924452544914965648817417584187765418574530022015332985180881550960471919677575813424115997887703835572620884902862345878679334873394254794071026868595650992810123472399371824006110964937224187482323470596285155983088399080504676677669537310786746193812352335030660606976202076458978906327322960153961317084962765592089887946469468788425138959175257384383147566558808842213812338624686982437062610204340763313236320362010237004719088727951217122588459391284965711572471709493078385289645078753583792119373035153033937495468700718348479102084614137836972525789512866426194616922572408927756332579558135211400226753023879780409948439757081470040480981479576670234734285309666146623732234880019987575881989674642782411371640608281335109424942838407007337461643096964311151920879126011262695738398162744807797934682206979262707852415708544806906859919559403647693986495596455722876578174761592084110873598860165597703873998008 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560290_1,cap_relativeHlawka320Band1BoxCap560291_1,cap_relativeHlawka320Band1BoxCap560291_2,cap_relativeHlawka320Band1BoxCap560291_3,cap_relativeHlawka320Band1BoxCap560290_2,cap_relativeHlawka320Band1BoxCap560290_0,cap_relativeHlawka320Band1BoxCap560290_4,cap_relativeHlawka320Band1BoxCap560291_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560291_0 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3570223894526306033980335083363696885750266651834300256090018352144751893647717115270334741081037111437798830205694406848238869498856270756429846566878269548455552674562054667518969360351451253984789057696723860144673784410645139385122152513687808 (-193781145554638146937577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560291_1 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3567261498879842095917885975587795397239669433070192929307868785248583627499779932419838877747528483014734292828637825147252597485307366927933135192548404801673736036855010461476689784833640843177056759003427991686243199007696130557778753931596032 (-193620354671213294087577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560291_2 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3562131894354967412380963520487067767751933301666344906711925037967200387177771488841780345451668060901581086759191386192349538868409281431285048896934961045956824174630317756378107454992153173927779248043615861558637607026598046426114645364420736 (-193341939494553823831327/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560291_3 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3570574382034934424521701625296522757235158692755200146953240909208999503068638183088826996291026680755730025296027798811435254953055183056586279327691693121317310810196370363890232689564051988258709479530936716945092078673759925695163521845842181 (-775200693905734809214939/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560291_4 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3569709623913169974644629026071864541249658182965738262140785474375630729461850149014803497971201125193345530967394569177904060931535851997976356762487696900909393166652202922437335517441210326916410400682540264383717760869804329874726509512642816 (-193753235049909949125077/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560291_5 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3570716441998672528876859217232171511320170722874549279207782162949714199774032531922866058523521888951970857496895364412034205660208273819302002493774487087161372108805452843013855827303087743638099380848340703520384492691342237800761881253794048 (-775231532156992405962241/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560291_6 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3566972924927101089905829080600057811744133917946492313058755192543473816236757515849082412711498865989987917905534181911749202303278817706683009441351827492982281572191010159435160686141305016637724646156260813661046563761753641323045442813567104 (-193604694340966314893827/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560291_7 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3567379621713643726423365053775751893785871589936408361618803012232873063048733549086038843974469966880540288867797514436960441794146479992904263801098123972277019977853959535717748381558681102581244806533998011630218581885967277571474614770618624 (-774507064068242263425259/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560291_8 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3569443398227551588964754952634355046722280582857160820858012192408198152977168419545299737088096962773691942620244775485154833981291392371615292739466223062675037956559515207737256638870648405730526522852287700166516003197094036327846936123166976 (-774955123561670326162857/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560291_9 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3566462170649700897945080288306241223991545859239216573163841801100608408451464140303909330008097956766505654311165973101908200309628296537025093300763196933761937275065381673131943686118262527366197586591821245139069526287594169727372445425078400 (-96788483097356342468827/23562500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560291 : ChartTree 47 8 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560291_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560291_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560291_2))
      (.leaf leaf_relativeHlawka320Band1BoxCap560291_3))
    (.split 1 true
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560291_4)
          (.leaf leaf_relativeHlawka320Band1BoxCap560291_5))
        (.leaf leaf_relativeHlawka320Band1BoxCap560291_6))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560291_7)
          (.leaf leaf_relativeHlawka320Band1BoxCap560291_8))
        (.leaf leaf_relativeHlawka320Band1BoxCap560291_9)))

private theorem support_relativeHlawka320Band1BoxCap560291 : ∀ j, ((model_relativeHlawka320Band1BoxCap560291.support j).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560291_0_valid : leaf_relativeHlawka320Band1BoxCap560291_0.Valid model_relativeHlawka320Band1BoxCap560291 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560291) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560291_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560291_1_valid : leaf_relativeHlawka320Band1BoxCap560291_1.Valid model_relativeHlawka320Band1BoxCap560291 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560291) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560291_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560291_2_valid : leaf_relativeHlawka320Band1BoxCap560291_2.Valid model_relativeHlawka320Band1BoxCap560291 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560291) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560291_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560291_3_valid : leaf_relativeHlawka320Band1BoxCap560291_3.Valid model_relativeHlawka320Band1BoxCap560291 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560291) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560291_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560291_4_valid : leaf_relativeHlawka320Band1BoxCap560291_4.Valid model_relativeHlawka320Band1BoxCap560291 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560291) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560291_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560291_5_valid : leaf_relativeHlawka320Band1BoxCap560291_5.Valid model_relativeHlawka320Band1BoxCap560291 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560291) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560291_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560291_6_valid : leaf_relativeHlawka320Band1BoxCap560291_6.Valid model_relativeHlawka320Band1BoxCap560291 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560291) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560291_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560291_7_valid : leaf_relativeHlawka320Band1BoxCap560291_7.Valid model_relativeHlawka320Band1BoxCap560291 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560291) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560291_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560291_8_valid : leaf_relativeHlawka320Band1BoxCap560291_8.Valid model_relativeHlawka320Band1BoxCap560291 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560291) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560291_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560291_9_valid : leaf_relativeHlawka320Band1BoxCap560291_9.Valid model_relativeHlawka320Band1BoxCap560291 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560291) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560291_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560291 : tree_relativeHlawka320Band1BoxCap560291.Valid model_relativeHlawka320Band1BoxCap560291 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560291_0_valid,leaf_relativeHlawka320Band1BoxCap560291_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560291_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560291_3_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560291_4_valid,leaf_relativeHlawka320Band1BoxCap560291_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560291_6_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560291_7_valid,leaf_relativeHlawka320Band1BoxCap560291_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560291_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560291 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560291.orders model_relativeHlawka320Band1BoxCap560291.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560291,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560291.orders model_relativeHlawka320Band1BoxCap560291.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560291.orders model_relativeHlawka320Band1BoxCap560291.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560291.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560290_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560291_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560291_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560291_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560291_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560291.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560291.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560291,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560291.signs i (model_relativeHlawka320Band1BoxCap560291.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560291 p (261/80 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n128,support_relativeHlawka320Band1BoxCap560291,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560291 valid_relativeHlawka320Band1BoxCap560291
private def cap_relativeHlawka320Band1BoxCap560292_3 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1248049852059/1250000000000:ℚ),(1525451/100000000:ℚ),(57779/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560292_3_valid : cap_relativeHlawka320Band1BoxCap560292_3.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560292_3) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(147390187/1250000000000:ℚ)⟩,⟨(42478253281/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42478253281/10000000000000:ℚ),(147390187/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560292_4 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9981658366541/10000000000000:ℚ),(1525327/100000000:ℚ),(496499/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560292_4_valid : cap_relativeHlawka320Band1BoxCap560292_4.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560292_4) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(147390187/1250000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(42478253281/10000000000000:ℚ),(147390187/1250000000000:ℚ)⟩,⟨(42478253281/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560292_5 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4976263651959/5000000000000:ℚ),(645053/20000000:ℚ),(276543/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560292_5_valid : cap_relativeHlawka320Band1BoxCap560292_5.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560292_5) (p:=(261/80:ℚ)) (caps:=![⟨(42478253281/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42478253281/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560292_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9984398816541/10000000000000:ℚ),(1525451/100000000:ℚ),(277139/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560292_8_valid : cap_relativeHlawka320Band1BoxCap560292_8.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560292_8) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(42478253281/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42478253281/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560292_9 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(1807/3125000:ℚ),(69339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560292_9_valid : cap_relativeHlawka320Band1BoxCap560292_9.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560292_9) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(147390187/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147390187/1250000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560292_10 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499313963493/2500000000000:ℚ),(62111/12500000:ℚ),(138667/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560292_10_valid : cap_relativeHlawka320Band1BoxCap560292_10.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560292_10) (p:=(261/80:ℚ)) (caps:=![⟨(147390187/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147390187/1250000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560292 : ChartReplay 128 145 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n128 (by decide) (131/91:ℚ) 1918416123782750388045575866394726362489607849346081780264103105343404729890525426103311263483990087993352561933852786707071525224687545827591396138837328103148270456012850355213024072014163899175952011615821400861975865785245737597931001351409805017849235656093487036876540385434978898364830776016857779188805398175138227986400245205049930940927831791952166757880606054539879128306555614241404898929303270053557302716002330394412590957970618180791371596900419622149733116385320516362380148146973108877658536640985937981302109868935300924757553076201571054326795298365752962853646878918535493971310469204717693519193639488319000737577886967556229625592266711463167077571544615551169983212272953048229254512879154263522349763522268176609945932930688782354541445773988331193314743385862362743831197276942302179510867627458490863972644513428085259207016681949855223369245808532051431039635701070797462308915173134679807637208950979746641501750639911705774482699542051394744694933175400102769019062945227203651929446800945046064000764864277773346177920219532423883643123841508422067107211171004696617882567099630039861672591466778991517807899859567296143111262441678274210210397868400262414910536330467189647561861269286972761210179627993094071517677634149660125413966789814842709485969331453939665837210151170023947185908689675040092225046858358477027031886210203433027294837584182012327851353086113113733051859166289123134825320585046238722978792232944577661763017049089530192110532717062116651989751208779992131239114572878169765316200474289894435341864245626368885838048982269157629140331779196943618184311311399258352616111590971219908565101051036937078900000861907243007809355061640796511382402892134345677261478663068045136037054830330249839434263270120897098683625914503535204912600864961677704555928217371367293843472968114854557565881781225469471308642889688854285186506213917127242177616439420064613352241781947973884469123796899948221847657092903640672530032446591341907127930219520722141395472214020738543021078025731082691841449811552178133570467098142683871236035297352798903857115919257122992293194532979157795331945367889758601906892320211520885783142011193624851894885246025283701401123761144966038637178587683147095677094993536804542137103118779402080252879240438206707354917373018461095158848971380086868007574363114417529214194192043623438466277804319585727932165031593672045166227165059055402566714267307483515458324828783807195643639976604005947394569329986346489156322701009554994198358344952036580136336898659714626697120673930716354373207817675629798766037647219346342840290126450905072639999871972632175575164051737073997425759896133124836146502826162801645212307169421944516170158920556544276418006041483679771059648607113902552245191067376298602052831374351983040036379507256860139641688429958994295255862021170994953155941154110366502945973205559238733501211540210215210927254308641204109859978379321993250927122590843312037102269329617065032867210143006764585475294875108335594237699048101304555071879973759519989550190001911665146487071576083318929731017591920827812906251576777120139000752178371879484031481286580254374613675297228964756307178846683205389708481930894214487875170653242536152762748362641438831430413101964172927695006868898963910176201353717301602900039752997166473438354527793762112921127836437934343594952412375650254669386949556307252087570660579469409986492791711279044072278329658837399307873098333964857335314603881424215659258934499874998724213919032983661034839810377141633938743823465660541103643332862456672942660619931332881448521798959050554419553250837061542548469935441737723170409108309624378737017137562695273926073021439928071800642218183123480841098327222980209228609580476632399699365294580 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560291_1,cap_relativeHlawka320Band1BoxCap560291_2,cap_relativeHlawka320Band1BoxCap560290_1,cap_relativeHlawka320Band1BoxCap560292_3,cap_relativeHlawka320Band1BoxCap560292_4,cap_relativeHlawka320Band1BoxCap560292_5,cap_relativeHlawka320Band1BoxCap560290_3,cap_relativeHlawka320Band1BoxCap560291_3,cap_relativeHlawka320Band1BoxCap560292_8,cap_relativeHlawka320Band1BoxCap560292_9,cap_relativeHlawka320Band1BoxCap560292_10,cap_relativeHlawka320Band1BoxCap560290_2,cap_relativeHlawka320Band1BoxCap560291_7,cap_relativeHlawka320Band1BoxCap560290_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560292_0 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570875640843257562990248276894999866608981899803583066190774023940611656349660491609759704429683148039576960553411206207562311092344306888030953453620634623572604748043988114966148953589585671128013561058348242762626717261850653602609591081083009 (-193816520021263067412577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_1 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570677501836261586240441420447402533586552919187530891342092260210332420117307512809378318258692905994597581138797764957852375724917665091803072928077044491457945526820250499575247998581303162506157643841277061113494131746428910038999884237320323 (-96902882204104585181327/23562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_2 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570791821818081739135623736172835631252707135582483669636856291661417089190214897648653169206762724537598711515439527137283695501069312944341762565221653433632391366233336277718954002087375416842036412897463307230681862929317829161410972558184708 (-15504957657557444873/3770000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_3 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570060397938043992902172655618081420718646917151707610450053041920022913526143308501376301414968627533881040193589985779278925762478337820520318334185577056105076075714033222794726178576000190176323795719725098309315101879809933717767867439186048 (-193772272181135309262577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_4 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3561908073073632250122135506002372749534870877936106951509514995209923650491812897237329689270194571683995776849186779556254681680767860345362878412885064657291261278146328666463440673676744679427347589230178912903089828317366525064384280633954566 (-193329786492486587037577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_5 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570685576384989264769279945786779885718135348910334529621374626274059137579480486223179983860829252723998015215712407429058603147572420739882132765818792499053854956454108362275665299437911667437471901636101726589540909229722234947206068913942659 (-155044966046856431095133/37700000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_6 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570614494309257020509632257686282224699306056104930655289801877789820564867573767599785661761000272828750373689214043963657088089092314606586252236289987433933619256324277778231567766621297144573312159967356356448587060489078153859178491419644035 (-155041875299832736375133/37700000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_7 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570847926908270670187347908798627811339787546826246461708766082545209379545598794708686215474243111232403983844704346225990111996165142909343404474630352469104920298058846687922739918353129063875227226687909877449470426750843408509802958383370500 (-387630029995553602462703/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_8 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570820186926352687814267436284919016829913744513395969452061958823616954030673939969692204645537976707376894210249702293516770303906022490872059438161459573051433309579696400109543073968207816398151437243852101302309303583350317610788986709758212 (-193813509578794778637577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_9 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3569723298552144191699520305967535227676494754429283661141203024050433051971011406673725364497774738225391602719306978493239125820608835573305015151170149345455381547294594015378998879938458043877483232234229957303979288971172024695685025932398856 (-775015899205320409762549/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_10 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570837169525611821834713111929241406936631570229753673417915686896928536218649150817567822615175325605194750149299485045808884553286714955257449064107848398884010502986409451544949812851381167595002397166171070071958852529319136385151235263062144 (-77525773309598214506821/18850000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_11 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3563466070274033303134675933040225535998198489786131125232309845570611067329135880617031615451235827421185342033959595289069889975355693938321447317172337337598512209414613572874112193296831633597867971788042955957478262980277391041200329513390342 (-773657396158586345374951/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_12 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3567729327814330388153343459341522416123493782543499793933714174710251626417304555485504333091459069339541947910141127632657316361457193857725096267939060364350939562973420713246486913165736614256204855975313106026918352872853078687700630127137025 (-6051429539401154951753/1472656250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_13 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3569010211711796385518784261202640209402016619174325005967764083888182491383191689977357875947121061209011799565965445227219974372058841662762965463821341968563037554322412744542034989655166877462252031445568962974898233657934591879407216430116993 (-193715266617590416912423/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_14 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3569625752794131448288364935435639743390182589714858096545175281910394256771649981240471388764987054733279150932621556695699186743139308403664354528437771748137968534582524858560993648970019227212905221864237998775423152716288551897467757009195270 (-387497358778433907150203/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_15 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570328446908859576238659527526848695834763590248998168167862326217227259798234332039034656774089140463350122716530462004971984763793800652856028049401854817143362497516259590684865490307993321455635357894348935303287979885549014244358740890505478 (-775147268673683053412857/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_16 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3566692581804674838374053133703730938488729519019084905947938021422047641872317594483301853379322352252255113328324319507828035134638391454989986761597488407007522902740517700791207475908409231906992883452630886006624578831186400374264405042548993 (-193589475164588837825077/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_17 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3568082289781439436251156518479918006699032749444689830677453330178543575017489880382472029144595295004964590069557573205777977823530530942624929726683824796431583325182743626375422133081890627683855240378260163148146069327226093256082385828229249 (-774659629517812008375049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_18 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570145857919896017336016660520784973969023203338111461728632795156796044572759052953300889797914075989001255771649555487833861286605499931541985821813398118984673055617916494224132820831812872262146620176424199785252278397235734609692322336587906 (-775107631382589716462857/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_19 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570650074417520103556637259002337774807566566343715851537998038594558820523283369018016345755828683829568876927916299996142217107197778892332387862509275267527930847437983446240811714356734496353722583936891795763609186111328425537243048149504130 (-775217098906853399275357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_20 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3567531214854265922071904646809310946490955253111376148765244734225220749414551399251984298547355103494120642887584416630054265649979112178143645002452285675772792924652121663061712338841146773547618446357142042053933469004215601292532517385163020 (-193634992883407052537731/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_21 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3566958442833254096253026967219238281658465981019492224338722207431575589216199471615274231511883926439543184246350358974404300133918977253170532601633166191939225713107697769205950134412943676070693553522126632293154431999683274202414734917165185 (-774415629004610195374741/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_22 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3570365641926868039254994731999244112892106399006150528146129773522572775797404752239497086279742406568513577488539562853141908147516451509636175659898379377702852539969557480527322498579578007556161472406238835829424998395545468155723498428948610 (-31006213973746262077/7540000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560292_23 : ReplayLeaf 145 14 := (decodeReplayLeaf 16 3566012574567177846708341835340918057423207589831813369253044983352135381148522924916412001908875728445004722477582089963459545344663279709864178053602671284729190429706463644038763205890729878513539710173463708630640619366414863442480193518985346 (-193552565315728529181481/47125000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560292 : ChartTree 145 14 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560292_0)
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.split 0 true
                  (.leaf leaf_relativeHlawka320Band1BoxCap560292_1)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560292_2))
                (.leaf leaf_relativeHlawka320Band1BoxCap560292_3))
              (.leaf leaf_relativeHlawka320Band1BoxCap560292_4))
            (.split 2 true
              (.split 0 false
                (.split 1 false
                  (.split 0 true
                    (.split 2 false
                      (.leaf leaf_relativeHlawka320Band1BoxCap560292_5)
                      (.leaf leaf_relativeHlawka320Band1BoxCap560292_6))
                    (.split 2 false
                      (.leaf leaf_relativeHlawka320Band1BoxCap560292_7)
                      (.leaf leaf_relativeHlawka320Band1BoxCap560292_8)))
                  (.leaf leaf_relativeHlawka320Band1BoxCap560292_9))
                (.leaf leaf_relativeHlawka320Band1BoxCap560292_10))
              (.leaf leaf_relativeHlawka320Band1BoxCap560292_11))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560292_12))
      (.split 2 true
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560292_13)
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560292_14)
            (.leaf leaf_relativeHlawka320Band1BoxCap560292_15)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560292_16)))
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560292_17)
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560292_18)
            (.leaf leaf_relativeHlawka320Band1BoxCap560292_19)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560292_20))
      (.split 2 true
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560292_21)
          (.leaf leaf_relativeHlawka320Band1BoxCap560292_22))
        (.leaf leaf_relativeHlawka320Band1BoxCap560292_23)))

private def supportIndex_relativeHlawka320Band1BoxCap560292 {n : ℕ} (start : ℕ) (h : start+n≤145)
    (j : Fin n) : Fin 145 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560292_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560292.support (supportIndex_relativeHlawka320Band1BoxCap560292 0 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560292_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560292.support (supportIndex_relativeHlawka320Band1BoxCap560292 64 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560292_through145 : ∀ j : Fin 17, ((model_relativeHlawka320Band1BoxCap560292.support (supportIndex_relativeHlawka320Band1BoxCap560292 128 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560292 : ∀ j, ((model_relativeHlawka320Band1BoxCap560292.support j).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560292 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560292_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560292 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560292_through128 a
    rwa [hEq] at hValid
  by_cases ht145 : j.val<145
  · let a : Fin 17 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560292 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560292_through145 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560292_0_valid : leaf_relativeHlawka320Band1BoxCap560292_0.Valid model_relativeHlawka320Band1BoxCap560292 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560292_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_1_valid : leaf_relativeHlawka320Band1BoxCap560292_1.Valid model_relativeHlawka320Band1BoxCap560292 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560292_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_2_valid : leaf_relativeHlawka320Band1BoxCap560292_2.Valid model_relativeHlawka320Band1BoxCap560292 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560292_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_3_valid : leaf_relativeHlawka320Band1BoxCap560292_3.Valid model_relativeHlawka320Band1BoxCap560292 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560292_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_4_valid : leaf_relativeHlawka320Band1BoxCap560292_4.Valid model_relativeHlawka320Band1BoxCap560292 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560292_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_5_valid : leaf_relativeHlawka320Band1BoxCap560292_5.Valid model_relativeHlawka320Band1BoxCap560292 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560292_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_6_valid : leaf_relativeHlawka320Band1BoxCap560292_6.Valid model_relativeHlawka320Band1BoxCap560292 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560292_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_7_valid : leaf_relativeHlawka320Band1BoxCap560292_7.Valid model_relativeHlawka320Band1BoxCap560292 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560292_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_8_valid : leaf_relativeHlawka320Band1BoxCap560292_8.Valid model_relativeHlawka320Band1BoxCap560292 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560292_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_9_valid : leaf_relativeHlawka320Band1BoxCap560292_9.Valid model_relativeHlawka320Band1BoxCap560292 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560292_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_10_valid : leaf_relativeHlawka320Band1BoxCap560292_10.Valid model_relativeHlawka320Band1BoxCap560292 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560292_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_11_valid : leaf_relativeHlawka320Band1BoxCap560292_11.Valid model_relativeHlawka320Band1BoxCap560292 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560292_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_12_valid : leaf_relativeHlawka320Band1BoxCap560292_12.Valid model_relativeHlawka320Band1BoxCap560292 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560292_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_13_valid : leaf_relativeHlawka320Band1BoxCap560292_13.Valid model_relativeHlawka320Band1BoxCap560292 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560292_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_14_valid : leaf_relativeHlawka320Band1BoxCap560292_14.Valid model_relativeHlawka320Band1BoxCap560292 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560292_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_15_valid : leaf_relativeHlawka320Band1BoxCap560292_15.Valid model_relativeHlawka320Band1BoxCap560292 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560292_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_16_valid : leaf_relativeHlawka320Band1BoxCap560292_16.Valid model_relativeHlawka320Band1BoxCap560292 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560292_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_17_valid : leaf_relativeHlawka320Band1BoxCap560292_17.Valid model_relativeHlawka320Band1BoxCap560292 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560292_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_18_valid : leaf_relativeHlawka320Band1BoxCap560292_18.Valid model_relativeHlawka320Band1BoxCap560292 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560292_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_19_valid : leaf_relativeHlawka320Band1BoxCap560292_19.Valid model_relativeHlawka320Band1BoxCap560292 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560292_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_20_valid : leaf_relativeHlawka320Band1BoxCap560292_20.Valid model_relativeHlawka320Band1BoxCap560292 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560292_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_21_valid : leaf_relativeHlawka320Band1BoxCap560292_21.Valid model_relativeHlawka320Band1BoxCap560292 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560292_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_22_valid : leaf_relativeHlawka320Band1BoxCap560292_22.Valid model_relativeHlawka320Band1BoxCap560292 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560292_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560292_23_valid : leaf_relativeHlawka320Band1BoxCap560292_23.Valid model_relativeHlawka320Band1BoxCap560292 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560292) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560292_23 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560292 : tree_relativeHlawka320Band1BoxCap560292.Valid model_relativeHlawka320Band1BoxCap560292 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560292_0_valid,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560292_1_valid,leaf_relativeHlawka320Band1BoxCap560292_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560292_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560292_4_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560292_5_valid,leaf_relativeHlawka320Band1BoxCap560292_6_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560292_7_valid,leaf_relativeHlawka320Band1BoxCap560292_8_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560292_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560292_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560292_11_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560292_12_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560292_13_valid,⟨leaf_relativeHlawka320Band1BoxCap560292_14_valid,leaf_relativeHlawka320Band1BoxCap560292_15_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560292_16_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560292_17_valid,⟨leaf_relativeHlawka320Band1BoxCap560292_18_valid,leaf_relativeHlawka320Band1BoxCap560292_19_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560292_20_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560292_21_valid,leaf_relativeHlawka320Band1BoxCap560292_22_valid⟩,leaf_relativeHlawka320Band1BoxCap560292_23_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560292 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560292.orders model_relativeHlawka320Band1BoxCap560292.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560292,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560292.orders model_relativeHlawka320Band1BoxCap560292.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560292.orders model_relativeHlawka320Band1BoxCap560292.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560292.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560291_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560291_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560292_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560292_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560292_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560291_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560292_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560292_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560292_10_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560291_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560290_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560292.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560292.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560292,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560292.signs i (model_relativeHlawka320Band1BoxCap560292.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560292 p (261/80 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n128,support_relativeHlawka320Band1BoxCap560292,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560292 valid_relativeHlawka320Band1BoxCap560292
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (261/80 : ℝ)≤p) (hb : p≤(131/40 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560290 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560291 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560292 p ha hb X h he ht

#print axioms solution
