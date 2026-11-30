-- Prove2me | solution 1 for Hlawka330.b3r48
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:18:13.13398+00:00
-- url     : https://prove2.me/submissions/2b210057-b0a5-49f4-88e5-e0148889f7be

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

def gridExponentsRelative279d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219749956070, 10219749956073), (10440863269732, 10440863269735), (10663327549690, 10663327549693),
  (10887130701116, 10887130701119), (11112260914282, 11112260914285), (11338706653794, 11338706653797), (11566456648382, 11566456648385),
  (11795499881202, 11795499881205), (12025825580632, 12025825580635), (12257423211518, 12257423211521), (12490282466848, 12490282466851),
  (12724393259829, 12724393259832), (12959745716335, 12959745716338), (13196330167715, 13196330167718), (13434137143927, 13434137143930),
  (13673157366994, 13673157366997), (13913381744745, 13913381744748), (14154801364845, 14154801364848), (14397407489078, 14397407489081),
  (14641191547887, 14641191547890), (14886145135141, 14886145135144), (15132260003131, 15132260003134), (15379528057771, 15379528057774),
  (15627941353998, 15627941354001), (15877492091364, 15877492091367), (16128172609805, 16128172609808), (16379975385578, 16379975385581),
  (16632893027358, 16632893027361), (16886918272494, 16886918272497), (17142043983407, 17142043983410), (17398263144119, 17398263144122),
  (17655568856927, 17655568856930), (17913954339194, 17913954339197), (18173412920256, 18173412920259), (18433938038454, 18433938038457),
  (18695523238261, 18695523238264), (18958162167523, 18958162167526), (19221848574795, 19221848574798), (19486576306766, 19486576306769),
  (19752339305784, 19752339305787), (20019131607459, 20019131607462), (20286947338350, 20286947338353), (20555780713734, 20555780713737),
  (20825626035446, 20825626035449), (21096477689794, 21096477689797), (21368330145539, 21368330145542), (21641177951948, 21641177951951),
  (21915015736903, 21915015736906), (22189838205075, 22189838205078), (22465640136156, 22465640136159), (22742416383147, 22742416383150),
  (23020161870694, 23020161870697), (23298871593487, 23298871593490), (23578540614697, 23578540614700), (23859164064471, 23859164064474),
  (24140737138459, 24140737138462), (24423255096403, 24423255096406), (24706713260749, 24706713260752), (24991107015318, 24991107015321),
  (25276431804003, 25276431804006), (25562683129506, 25562683129509), (25849856552121, 25849856552124), (26137947688537, 26137947688540),
  (26426952210688, 26426952210691)
]

def supportGridRelative279d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative279d80n64[i.val]!⟩

theorem supportGridValidRelative279d80n64 : supportGridRelative279d80n64.Valid (279/199:ℚ) (279/199:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (139/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55187924391/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (377701950863/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305187924391/250000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305187924391/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(139/40:ℚ)) ⟨305187924391, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3429581194773/2500000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3429581194773/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(139/40:ℚ)) ⟨3429581194773, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (139/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1211800541/959100000:ℚ),(1683034629/799250000:ℚ),(727283/1000000:ℚ),(55187924391/250000000000:ℚ),(377701950863/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0480_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0480_0_valid : cap_relativeHlawka330Band3Box0480_0.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0480_0) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0480_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(167411/100000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0480_1_valid : cap_relativeHlawka330Band3Box0480_1.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0480_1) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0480_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(463923/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0480_2_valid : cap_relativeHlawka330Band3Box0480_2.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0480_2) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0480_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(6693/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0480_3_valid : cap_relativeHlawka330Band3Box0480_3.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0480_3) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0480_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961975026767/10000000000000:ℚ),(1688367/100000000:ℚ),(1688367/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0480_4_valid : cap_relativeHlawka330Band3Box0480_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0480_4) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0480 : ChartReplay 64 96 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n64 (by decide) (279/199:ℚ) 5575446785313898845813782405231261006034495094628860559991343529431054858324768983416416510196674673453471027985159184374541018437411585071290181907999343207180126231322011655139636788469686634136476770976961563458429887456947699309392678306976512125962699487023850326543812659991696189982027938151594887359870234885769818715128574789836538631551541229329075839720561381902872697826566103802410460460653372740694039677617308557792398231148759600471930530274914798433027185438582059109010137138221565769966641867561968490239474204012686531145465119102352919348592529550181652123474238354730568056059036959944138638271427176866948810081625969049388654051814371161626599064794612261956785291616614349665637786906788811151776932859911056496884746801073958109580510558613385941015946861567952951407921595967115428074402709592910111843158303602136702748638392318728752343494530703308881994446636619684095705672209978816103291437618267522542907105053467860315407065090582454856389221786378154905589980261483740614866918150335619512846043927680308815709522782498891093817886468121262279145719949477108118336774795576268183844800060996577022927029628191475760406111112837548446902424550389942767521781991821093524715837541263990574492820994587097529611388952672382845450464634840909611323116167296952962302712321964190481514864381644414572958678083273924129923178001308689115732950947950284957701728445367539859823328802229302288278093881730443210499168032238523365678320549365588487474325503552456362716266297786536734207654709062582642011004580422027452161662653616315445989786324192093142957237730593584583945774711050028491505731964551982230575317020029185434968109022385086197657022160058951844545964502012176856447180498268072576494388264773359058981742604227466566788106967429167421721867238644610146987619840371557642853364012185865397675044986975466265882786210573735843613824127977633006392792035809323659810717594749679977708237123727233676170549394492698749638316209572266720137263767424844391810887992029150626838798428282483517400120161856287619400720444547758505384240639299295381158765187821608549021946158279336543891305490576798229942382370644998914247659982140265730938535069172902204123039837302948951400206046420238041857128794537700596831681104427804841013286689746707007099507951061577963352734493601341042489811583366064843823867648665316351759578633363841408419364137225569820285888745112682104000771173057407306953931220875448520088715250915084634931653516497463464366 j.val
  caps := ![cap_relativeHlawka330Band3Box0480_0,cap_relativeHlawka330Band3Box0480_1,cap_relativeHlawka330Band3Box0480_2,cap_relativeHlawka330Band3Box0480_3,cap_relativeHlawka330Band3Box0480_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0480_0 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3964544351390099167969865239016175140422387173192411190400782913854516207227737228440371069679591965391819019889389128710356705233527513106422271963467758382491268934013385526878662517444889181667639858571566454154668720335191277293049046376227072 (-456195121195826396797581/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_1 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3975158684302263769980907606782452315225699280035054641799801129390908227068372083816422910441091542542051289276185595122009638164199139585298960834904932051300653323638198869188076552828221235403063083186778047691138787448220618295029722519535745 (-3573566359235788752669/780517578125000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_2 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3976257343867805623187714475224073417788515337705250577552625209854823158705274623594971768929629345693918460347920083393259977278335298459984792852035797115045877807562891199169330376045981761530207519347712331025539485208194238214914026291962114 (-457542924783326620946169/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_3 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3976525210510101917978368760266393392170585220824109920150567558984650946719036771829859591549242795917477493134194155606965291085527513907607860428532846400152745034324534634870046682081156337364016723674100592359087625860960123598348211484991744 (-146423597078612468697/31970000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_4 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3977020258487880447340334919265415479088658304068758280094977703340975144119231836766948062166620857902656490297842413793628306668188945795032329195753689545323407701138021187197676928419014367386518454616845094307727127433773830743258122684498049 (-14300959712770945722483/3122070312500000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_5 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3976500726394605744327560959798872228464217319452283148517368403086886946576449545206901346683922394782858672424756218889058286305913943246235914310270047815265068247603159211221050739680399721124738424607738959608008095566671405580211365125402753 (-457570928255884734858669/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_6 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3976448762766506131669541974444910299162202341603320253554886451429082278093989854222947111815064425391791605673355667550083298602353148375873836059049584857877281297894065775294332805467281818835762738850942095162806742788772759022666313020543105 (-457564946945341353078831/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_7 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3976287896918312744165524856225663150876126739853245724734843619876563020328923629643376871758643298783588717244487384126507861267842250930920802749238055547340815790896870151835178533544038328860162170586502087374300701727858208009960147951460481 (-18301857421589390673/3996250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_8 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3975841582749143566371386845690069720609006462113366655888397729794185801818374633866604280262488880472507713657384888198410106342841914414823226209745889843878877619699750362658155267994607944534140145436148458933031494240403122754824210975662339 (-457495073762567469382257/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_9 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3976102234391447438458185766968692005854793278820592234628721128334978669720452688880941480631047023694745760894060179101693510760828879447301097596156177349232799819999068672934805708241998037563388316293394490201292196235899026119068232791466244 (-457525076826142841921169/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_10 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3977058729805525881186478224509593608050669122897508712062805456993886610833171243070148707303443479763108990195639434886224017938398090402786506368054246580522618695507659682877392473672078033463246612307490847332100980032649251762244599546487042 (-3661081134955904245492707/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_11 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3976865956466394061012901134054490599640120300605214436309584616738380734403715733664892546958156205314215056138926920147993344166757413379575332196668520769407747108752369154290325607694385989493747291570109925972168045555222381041850292278763778 (-3660903587864841957937059/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0480_12 : ReplayLeaf 96 5 := (decodeReplayLeaf 16 3976713191213859917939354507687510372465527253313645246766636786646827368006306361060608322367111706495776946666294545454164497916203388663236719841442573966248816285126133714486064560803741443190219170354746025385087735852881353902110652478628098 (-457595377991693802885081/99906250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0480 : ChartTree 96 5 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band3Box0480_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band3Box0480_1)
        (.leaf leaf_relativeHlawka330Band3Box0480_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band3Box0480_3)
      (.split 0 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0480_4)
            (.leaf leaf_relativeHlawka330Band3Box0480_5))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0480_6)
            (.leaf leaf_relativeHlawka330Band3Box0480_7)))
        (.split 1 true
          (.split 2 true
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0480_8)
              (.leaf leaf_relativeHlawka330Band3Box0480_9))
            (.leaf leaf_relativeHlawka330Band3Box0480_10))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0480_11)
            (.leaf leaf_relativeHlawka330Band3Box0480_12)))))

private def supportIndex_relativeHlawka330Band3Box0480 {n : ℕ} (start : ℕ) (h : start+n≤96)
    (j : Fin n) : Fin 96 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0480_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0480.support (supportIndex_relativeHlawka330Band3Box0480 0 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0480_through96 : ∀ j : Fin 32, ((model_relativeHlawka330Band3Box0480.support (supportIndex_relativeHlawka330Band3Box0480 64 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0480 : ∀ j, ((model_relativeHlawka330Band3Box0480.support j).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0480 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0480_through64 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 32 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0480 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0480_through96 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0480_0_valid : leaf_relativeHlawka330Band3Box0480_0.Valid model_relativeHlawka330Band3Box0480 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0480_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_1_valid : leaf_relativeHlawka330Band3Box0480_1.Valid model_relativeHlawka330Band3Box0480 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0480_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_2_valid : leaf_relativeHlawka330Band3Box0480_2.Valid model_relativeHlawka330Band3Box0480 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0480_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_3_valid : leaf_relativeHlawka330Band3Box0480_3.Valid model_relativeHlawka330Band3Box0480 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0480_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_4_valid : leaf_relativeHlawka330Band3Box0480_4.Valid model_relativeHlawka330Band3Box0480 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0480_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_5_valid : leaf_relativeHlawka330Band3Box0480_5.Valid model_relativeHlawka330Band3Box0480 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0480_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_6_valid : leaf_relativeHlawka330Band3Box0480_6.Valid model_relativeHlawka330Band3Box0480 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0480_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_7_valid : leaf_relativeHlawka330Band3Box0480_7.Valid model_relativeHlawka330Band3Box0480 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0480_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_8_valid : leaf_relativeHlawka330Band3Box0480_8.Valid model_relativeHlawka330Band3Box0480 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band3Box0480_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_9_valid : leaf_relativeHlawka330Band3Box0480_9.Valid model_relativeHlawka330Band3Box0480 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0480_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_10_valid : leaf_relativeHlawka330Band3Box0480_10.Valid model_relativeHlawka330Band3Box0480 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0480_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_11_valid : leaf_relativeHlawka330Band3Box0480_11.Valid model_relativeHlawka330Band3Box0480 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0480_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0480_12_valid : leaf_relativeHlawka330Band3Box0480_12.Valid model_relativeHlawka330Band3Box0480 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0480_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0480 : tree_relativeHlawka330Band3Box0480.Valid model_relativeHlawka330Band3Box0480 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band3Box0480_0_valid,⟨leaf_relativeHlawka330Band3Box0480_1_valid,leaf_relativeHlawka330Band3Box0480_2_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0480_3_valid,⟨⟨⟨leaf_relativeHlawka330Band3Box0480_4_valid,leaf_relativeHlawka330Band3Box0480_5_valid⟩,⟨leaf_relativeHlawka330Band3Box0480_6_valid,leaf_relativeHlawka330Band3Box0480_7_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0480_8_valid,leaf_relativeHlawka330Band3Box0480_9_valid⟩,leaf_relativeHlawka330Band3Box0480_10_valid⟩,⟨leaf_relativeHlawka330Band3Box0480_11_valid,leaf_relativeHlawka330Band3Box0480_12_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0480 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0480.orders model_relativeHlawka330Band3Box0480.signs := by
    simpa only [model_relativeHlawka330Band3Box0480,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0480.orders model_relativeHlawka330Band3Box0480.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0480.orders model_relativeHlawka330Band3Box0480.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0480.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0480_0_valid
    · exact cap_relativeHlawka330Band3Box0480_1_valid
    · exact cap_relativeHlawka330Band3Box0480_2_valid
    · exact cap_relativeHlawka330Band3Box0480_3_valid
    · exact cap_relativeHlawka330Band3Box0480_4_valid
  have hExtra : model_relativeHlawka330Band3Box0480.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0480.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0480,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0480.signs i (model_relativeHlawka330Band3Box0480.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0480 p (139/40 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n64,support_relativeHlawka330Band3Box0480,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0480 valid_relativeHlawka330Band3Box0480
private def model_relativeHlawka330Band3Box0481 : ChartReplay 64 50 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n64 (by decide) (279/199:ℚ) 14197343653143258686789095086967982878950720553641306108454786984819069835327135628316915174574091073282475993591520320881635179462917845676417639563643104793270556562623589486341698970029147886422697310452799238593785518613789060338526534392307425988545195845500248799422050837674526177902419956272958346694368480852637206556693491596143539526520002618442883844377337911318005041550641901136860749566706031303169443487820224073837861379554408381643424444805465567572854192950671384911829480271433245775748966300272721322859135647256229711706692716556831818533315324138691805124140004872522235035272674241398536231844782259395798540167020481823943099348560985464016934760083391041658130567761254335115203565801913070891893628610993161695398487071342135255109774556560960491389436938060739292131975624079562940851429625005473254183491787533577299019611460400706904815310462601526824559696380316178646633173585222079729806539793785085908900647996808309932899199134721204666721945987008463065038451523207859173892840575529446518358017889382187692559716714285875123344846444105551706773536396366036449676210136361596163578109387590601987473865045010985833177943850041721893002670872286316474735955108973706217046085232322021538933088540451838999293964270386952470978269153357614610205922260008564132 j.val
  caps := ![cap_relativeHlawka330Band3Box0480_0,cap_relativeHlawka330Band3Box0480_1,cap_relativeHlawka330Band3Box0480_2,cap_relativeHlawka330Band3Box0480_3,cap_relativeHlawka330Band3Box0480_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0481_0 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3976266277965268393709852067647597502541603739341287864098488514305232413954068363689053580094371450968223551780507805913047616497938990316900575861952231124622819011480620581350993063217822675364114785776558695353218819566416313358215761805025536 (-457543957573193063403831/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0481_1 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3974722867046439782340064068287691107289588131683625025007083616802540973035876815738786249056334473058358955123302360487302530226116744980839402057185342919858119274204235124253837789952877060632024945938630081485393026435184303965647812468854913 (-146357233358709747027/31970000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0481_2 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3976419199499391086386675183482056020411801367324573688045320270349140395240438869734831486208294602206827012750266085270490721470384086401154944731871311616982300878418784454934423920065429683424047491819977034607832075405131994104788105071010050 (-457561546091322972502419/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0481_3 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3974038900675372718592212489384768639704391428321318221170990856529088829023802127070780719749915848633332342477971863264773984109373522711491975842086417116425300455284543843714441813528722267226433086367590558606938620200290207168554673823514753 (-457287643747211469770463/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0481_4 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3976166648452746230173565709067894221820011005023571567571117430427704045385395100117292044177240626826875712560886627070143395902378778460049838358451084397817766819409921880570048325741196292042109631747943000219896029896160329141843515259592833 (-3660259822585320103356411/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0481_5 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3975270712154121801395505477318484096026417755491830000695781148530844507604663042178303942580368263323657397376426413572516983452365919056289775425377777641790679635051917772771132912918450610518199047610124357941666229497931161495005177113583874 (-228714697713624778571169/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0481_6 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3976926203018672575236132502488432910851636207254632779095667835926621237649885848201693548832224329351423920788419676207009244483107785829793209757616213782008669514606155261607120725569207902610214142738978792543174697670803863243796368376570114 (-3660959023463201908762941/799250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0481 : ChartTree 50 5 :=
  .split 1 false
    (.leaf leaf_relativeHlawka330Band3Box0481_0)
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band3Box0481_1)
        (.leaf leaf_relativeHlawka330Band3Box0481_2))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0481_3)
          (.leaf leaf_relativeHlawka330Band3Box0481_4))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0481_5)
          (.leaf leaf_relativeHlawka330Band3Box0481_6))))

private theorem support_relativeHlawka330Band3Box0481 : ∀ j, ((model_relativeHlawka330Band3Box0481.support j).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0481_0_valid : leaf_relativeHlawka330Band3Box0481_0.Valid model_relativeHlawka330Band3Box0481 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0481) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 false false) leaf_relativeHlawka330Band3Box0481_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0481_1_valid : leaf_relativeHlawka330Band3Box0481_1.Valid model_relativeHlawka330Band3Box0481 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0481) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0481_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0481_2_valid : leaf_relativeHlawka330Band3Box0481_2.Valid model_relativeHlawka330Band3Box0481 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0481) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0481_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0481_3_valid : leaf_relativeHlawka330Band3Box0481_3.Valid model_relativeHlawka330Band3Box0481 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0481) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0481_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0481_4_valid : leaf_relativeHlawka330Band3Box0481_4.Valid model_relativeHlawka330Band3Box0481 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0481) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0481_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0481_5_valid : leaf_relativeHlawka330Band3Box0481_5.Valid model_relativeHlawka330Band3Box0481 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0481) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0481_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0481_6_valid : leaf_relativeHlawka330Band3Box0481_6.Valid model_relativeHlawka330Band3Box0481 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0481) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0481_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0481 : tree_relativeHlawka330Band3Box0481.Valid model_relativeHlawka330Band3Box0481 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0481_0_valid,⟨⟨leaf_relativeHlawka330Band3Box0481_1_valid,leaf_relativeHlawka330Band3Box0481_2_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0481_3_valid,leaf_relativeHlawka330Band3Box0481_4_valid⟩,⟨leaf_relativeHlawka330Band3Box0481_5_valid,leaf_relativeHlawka330Band3Box0481_6_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0481 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0481.orders model_relativeHlawka330Band3Box0481.signs := by
    simpa only [model_relativeHlawka330Band3Box0481,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0481.orders model_relativeHlawka330Band3Box0481.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0481.orders model_relativeHlawka330Band3Box0481.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0481.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0480_0_valid
    · exact cap_relativeHlawka330Band3Box0480_1_valid
    · exact cap_relativeHlawka330Band3Box0480_2_valid
    · exact cap_relativeHlawka330Band3Box0480_3_valid
    · exact cap_relativeHlawka330Band3Box0480_4_valid
  have hExtra : model_relativeHlawka330Band3Box0481.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0481.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0481,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0481.signs i (model_relativeHlawka330Band3Box0481.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0481 p (139/40 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n64,support_relativeHlawka330Band3Box0481,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0481 valid_relativeHlawka330Band3Box0481
private def cap_relativeHlawka330Band3Box0482_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(167411/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0482_3_valid : cap_relativeHlawka330Band3Box0482_3.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0482_3) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0482_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(6693/4000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0482_4_valid : cap_relativeHlawka330Band3Box0482_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0482_4) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0482_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0482_7_valid : cap_relativeHlawka330Band3Box0482_7.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0482_7) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0482_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(463923/50000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0482_8_valid : cap_relativeHlawka330Band3Box0482_8.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0482_8) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0482 : ChartReplay 64 68 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n64 (by decide) (279/199:ℚ) 158473018375932667487140324413804154083956699124832739543996698033120004682919146208566398806848679559430906958476891939737791030157439685610155326777896362056510804327709718659925925526372102742100588359583252974080869074579038794378816767905000607639443574301190737061818268946915376747209240282912979319313891216411462083504613436850302127803683628640737003701498552691725672374120582389420646698036879998307420228587492061971392022691148066626628678045687154595349161945326851624226946649763430988227791048687350174073305406868841659729942217905393131073151912580318642107921049599947012110705074793060120431855349937251163450254118576816475827555264207878369979267200414852519126957061688620312491218638124447926409116698529451611754706126902962287052712864701816509749012577372170076504136997737616860915924351359181405273882449119397551112948199304449828509977053710991392322321953232826899927428398086996557114480862548176575553014584014233250396231654503646982404902411324901581234398515961851409549382022629557647458369607495002843941424659506804604601912135019149827498676480634808127598339270410855390473897358732181453980695804413357758123150135057473713365293150188573044986734012735202762798625164930540066159090660510645682141781968134842784177180787622824930162653857129642597263757894846647096594722237701155238598776347373390205825995631297379158851330552058789421826691717807976362897776390524124347425268287643133187090074046937841252996635258866280456701432121092211038150546487860936764769866964193282526713430258352896587099394725659315224755624295688155786753850643777807933526194992682927493739093834692525951945106518607190649080287666859737436126035408943592486423767224375101687892677057225867548160415909802024465729360215684903384 j.val
  caps := ![cap_relativeHlawka330Band3Box0480_1,cap_relativeHlawka330Band3Box0480_0,cap_relativeHlawka330Band3Box0480_3,cap_relativeHlawka330Band3Box0482_3,cap_relativeHlawka330Band3Box0482_4,cap_relativeHlawka330Band3Box0480_4,cap_relativeHlawka330Band3Box0480_2,cap_relativeHlawka330Band3Box0482_7,cap_relativeHlawka330Band3Box0482_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0482_0 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3976914013054787675208860367536919674499820715267225224964929819180278473447558302207462973006065601983861172534244303690519291792760081036169337314950502766135747642272997746635077865921829117778050747161745245685011833929754260151896027822329985 (-457618483642727381958669/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0482_1 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3976792035275142387049814985204674287888887653657205836097104401788883470497640794152202004786886573195309965134521824222993102483735404748497840717874449534492814738730589877549967416130420712870828647499481304031091410373009401281456665425191170 (-1830417798551079604709691/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0482_2 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3976805215022420146366322603664674157195123155825059893703615894322959683263165983738043841735963438361170961645542405358126876660074384864295867003062607823706316621700682313736050385622753036908016905937401236433579575944235199980772233829785858 (-1830423874192884878880663/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0482_3 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3972384920532842000521596662931142908249109041315740893427287108672981675779041506622900979632045850412635616833136126367637939882981093388574485579992473274996848852705151653987339275525875151029152921507787243878593970725608030509806295304478978 (-9141946529016312309/1998125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0482_4 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3975320201323740597418323142771537156048175178564066313979659535622973941157176762325425355837306739211556798304001955567334234284676112741588960693848859580484903150458728996093241452763205811455724568896155937921943371040847574638403070197604482 (-365948064241199316134997/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0482_5 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3976198660131410240143029955033903467986240279967644385745473875856592569590522769074310939200395403727416632887279236633709945506600324360325042757813839865808460942920269318879180706678784412246296296415349231952442148978488466833378356311478402 (-457536166555971738489213/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0482_6 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3976685164715696715980097542580202498929762267005190622269938876454738722260490838698922727872471107800436440579184503791255329325016131939726540770880801926803784658279740784893722378231563356258589135297585909286506673955798643801782961860878598 (-228796074796226392112853/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0482_7 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3976909324607139565120254006334202102071290632042261796931190300415529385334050011152542148720845566011397843852705057653821867006339797514282277653078440656110497600489319454193028320318140439562002216242351793065242814598764528965247654065447170 (-228808972208360887653831/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0482_8 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3976174540672953732077911584695274007620546662797242800667170735805427812944854581318379171753600138070284773871616098125959609667886285024936761419283241148993262125680733507136213985725427323950008377769582334282421551986121843805212420807827586 (-228766698848935253853831/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0482_9 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3976550241611156277250100457299567541241263427555730276699731154834418247853115958399309248216926442039284222744854459777586823010587152153798698837975522120185928914097348283397985658608208465570256888547876671246944554223434249223433003220967686 (-146424520806303807783/31970000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0482 : ChartTree 68 9 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band3Box0482_0)
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0482_1)
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0482_2)
              (.leaf leaf_relativeHlawka330Band3Box0482_3)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0482_4)
            (.leaf leaf_relativeHlawka330Band3Box0482_5)))
        (.leaf leaf_relativeHlawka330Band3Box0482_6))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0482_7)
          (.leaf leaf_relativeHlawka330Band3Box0482_8))
        (.leaf leaf_relativeHlawka330Band3Box0482_9)))

private def supportIndex_relativeHlawka330Band3Box0482 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0482_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0482.support (supportIndex_relativeHlawka330Band3Box0482 0 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0482_through68 : ∀ j : Fin 4, ((model_relativeHlawka330Band3Box0482.support (supportIndex_relativeHlawka330Band3Box0482 64 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0482 : ∀ j, ((model_relativeHlawka330Band3Box0482.support j).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0482 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0482_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0482 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0482_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0482_0_valid : leaf_relativeHlawka330Band3Box0482_0.Valid model_relativeHlawka330Band3Box0482 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0482) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band3Box0482_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0482_1_valid : leaf_relativeHlawka330Band3Box0482_1.Valid model_relativeHlawka330Band3Box0482 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0482) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0482_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0482_2_valid : leaf_relativeHlawka330Band3Box0482_2.Valid model_relativeHlawka330Band3Box0482 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0482) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0482_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0482_3_valid : leaf_relativeHlawka330Band3Box0482_3.Valid model_relativeHlawka330Band3Box0482 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0482) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0482_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0482_4_valid : leaf_relativeHlawka330Band3Box0482_4.Valid model_relativeHlawka330Band3Box0482 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0482) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0482_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0482_5_valid : leaf_relativeHlawka330Band3Box0482_5.Valid model_relativeHlawka330Band3Box0482 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0482) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0482_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0482_6_valid : leaf_relativeHlawka330Band3Box0482_6.Valid model_relativeHlawka330Band3Box0482 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0482) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0482_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0482_7_valid : leaf_relativeHlawka330Band3Box0482_7.Valid model_relativeHlawka330Band3Box0482 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0482) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0482_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0482_8_valid : leaf_relativeHlawka330Band3Box0482_8.Valid model_relativeHlawka330Band3Box0482 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0482) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0482_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0482_9_valid : leaf_relativeHlawka330Band3Box0482_9.Valid model_relativeHlawka330Band3Box0482 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0482) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0482_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0482 : tree_relativeHlawka330Band3Box0482.Valid model_relativeHlawka330Band3Box0482 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0482_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0482_1_valid,⟨leaf_relativeHlawka330Band3Box0482_2_valid,leaf_relativeHlawka330Band3Box0482_3_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0482_4_valid,leaf_relativeHlawka330Band3Box0482_5_valid⟩⟩,leaf_relativeHlawka330Band3Box0482_6_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0482_7_valid,leaf_relativeHlawka330Band3Box0482_8_valid⟩,leaf_relativeHlawka330Band3Box0482_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0482 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0482.orders model_relativeHlawka330Band3Box0482.signs := by
    simpa only [model_relativeHlawka330Band3Box0482,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0482.orders model_relativeHlawka330Band3Box0482.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0482.orders model_relativeHlawka330Band3Box0482.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0482.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0480_1_valid
    · exact cap_relativeHlawka330Band3Box0480_0_valid
    · exact cap_relativeHlawka330Band3Box0480_3_valid
    · exact cap_relativeHlawka330Band3Box0482_3_valid
    · exact cap_relativeHlawka330Band3Box0482_4_valid
    · exact cap_relativeHlawka330Band3Box0480_4_valid
    · exact cap_relativeHlawka330Band3Box0480_2_valid
    · exact cap_relativeHlawka330Band3Box0482_7_valid
    · exact cap_relativeHlawka330Band3Box0482_8_valid
  have hExtra : model_relativeHlawka330Band3Box0482.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0482.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0482,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0482.signs i (model_relativeHlawka330Band3Box0482.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0482 p (139/40 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n64,support_relativeHlawka330Band3Box0482,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0482 valid_relativeHlawka330Band3Box0482
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (139/40 : ℝ)≤p) (hb : p≤(279/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0480 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0481 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0482 p ha hb X h he ht

#print axioms solution
