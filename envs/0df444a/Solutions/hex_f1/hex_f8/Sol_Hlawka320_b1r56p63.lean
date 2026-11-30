-- Prove2me | solution 1 for Hlawka320.b1r56p63
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:51:08.993593+00:00
-- url     : https://prove2.me/submissions/475b6f29-67ec-4103-9c6c-6e5338ba7a61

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

def gridExponentsRelative527d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225131862264, 10225131862267), (10451778848714, 10451778848717), (10679927967309, 10679927967312),
  (10909566530319, 10909566530322), (11140682142808, 11140682142811), (11373262691722, 11373262691725), (11607296335526, 11607296335529),
  (11842771494370, 11842771494373), (12079676840738, 12079676840741), (12318001290558, 12318001290561), (12557733994742, 12557733994745),
  (12798864331127, 12798864331130), (13041381896796, 13041381896799), (13285276500756, 13285276500759), (13530538156952, 13530538156955),
  (13777157077594, 13777157077597), (14025123666789, 14025123666792), (14274428514442, 14274428514445), (14525062390439, 14525062390442),
  (14777016239065, 14777016239068), (15030281173669, 15030281173672), (15284848471551, 15284848471554), (15540709569059, 15540709569062),
  (15797856056893, 15797856056896), (16056279675589, 16056279675592), (16315972311202, 16315972311205), (16576925991138, 16576925991141),
  (16839132880172, 16839132880175), (17102585276602, 17102585276605), (17367275608564, 17367275608567), (17633196430478, 17633196430481),
  (17900340419635, 17900340419638), (18168700372906, 18168700372909), (18438269203572, 18438269203575), (18709039938276, 18709039938279),
  (18981005714073, 18981005714076), (19254159775602, 19254159775605), (19528495472339, 19528495472342), (19804006255964, 19804006255967),
  (20080685677804, 20080685677807), (20358527386379, 20358527386382), (20637525125015, 20637525125018), (20917672729552, 20917672729555),
  (21198964126121, 21198964126124), (21481393328993, 21481393328996), (21764954438506, 21764954438509), (22049641639052, 22049641639055),
  (22335449197131, 22335449197134), (22622371459469, 22622371459472), (22910402851193, 22910402851196), (23199537874065, 23199537874068),
  (23489771104769, 23489771104772), (23781097193254, 23781097193257), (24073510861122, 24073510861125), (24367006900069, 24367006900072),
  (24661580170376, 24661580170379), (24957225599433, 24957225599436), (25253938180322, 25253938180325), (25551712970429, 25551712970432),
  (25850545090104, 25850545090107), (26150429721354, 26150429721357), (26451362106577, 26451362106580), (26753337547333, 26753337547336),
  (27056351403144, 27056351403147)
]

def supportGridRelative527d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative527d160n64[i.val]!⟩

theorem supportGridValidRelative527d160n64 : supportGridRelative527d160n64.Valid (527/367:ℚ) (527/367:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (263/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1173593981437/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1620738521469/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6173593981437/5000000000000 : ℝ) ^ (263/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6173593981437/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(263/80:ℚ)) ⟨6173593981437, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13967926484343/10000000000000 : ℝ) ^ (263/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13967926484343/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(263/80:ℚ)) ⟨13967926484343, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (263/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(408340481/341900000:ℚ),(382364577/170950000:ℚ),(71317/100000:ℚ),(1173593981437/5000000000000:ℚ),(1620738521469/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560630_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(261309/100000000:ℚ),(261309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560630_0_valid : cap_relativeHlawka320Band1BoxCap560630_0.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560630_0) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560630_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493685805791/2500000000000:ℚ),(130557/50000000:ℚ),(2281851/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560630_1_valid : cap_relativeHlawka320Band1BoxCap560630_1.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560630_1) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560630_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2493685805791/2500000000000:ℚ),(2281851/100000000:ℚ),(130557/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560630_2_valid : cap_relativeHlawka320Band1BoxCap560630_2.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560630_2) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560630_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(261309/100000000:ℚ),(63579/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560630_3_valid : cap_relativeHlawka320Band1BoxCap560630_3.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560630_3) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560630_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(63579/5000000:ℚ),(261309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560630_4_valid : cap_relativeHlawka320Band1BoxCap560630_4.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560630_4) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560630_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987371613229/5000000000000:ℚ),(254127/20000000:ℚ),(2281851/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560630_5_valid : cap_relativeHlawka320Band1BoxCap560630_5.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560630_5) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560630_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974763175729/5000000000000:ℚ),(2280157/100000000:ℚ),(2280157/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560630_6_valid : cap_relativeHlawka320Band1BoxCap560630_6.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560630_6) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560630_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987371613229/5000000000000:ℚ),(2281851/100000000:ℚ),(254127/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560630_7_valid : cap_relativeHlawka320Band1BoxCap560630_7.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560630_7) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560630 : ChartReplay 64 157 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative527d160n64 (by decide) (527/367:ℚ) 175344907287305946960641781940020997825809112936897124772095928671560444665054223475361382927590873677400400693340056490268370259379625659245759067411268438412975504180758172541469487991589039710398613065066005482688816115738730258353008669950872468921714777902152885873862838716951266213739811224846205262645289953742037149450500712380203587365131753593107958917418381317124825987920464739355908321102069436431473163824853209494613239835517694304799067250704008009585073285760951616024976074562127402456418503108519584940332583317240198813855663023982310281603950658985609526916414610887563681094049216032658267304699439243089458065274279033951425547167609703004035027683425908460316834454313704117446155772747790634874060278383750715510298091184859005779959069295415749729778668969986363053990512326204606663153428914619848893256448450491579677421646388488331787266812708321878390565597267696771807688086122700934846395290839373510956136033101428914021697087723959963582304243564408001140300016868031466527379225633218665839836885804342014563302035301242052024959211124817183480848021469670581969879092125188499297554440532914174313956892319903509034988407611731089257633049368682993399379330964190351813055428451244596778246681694651987847109157407969290515999173772309499590812043782800597185833771339588601393247151355705135487386554954972614688329289382246085218918323703086502796417008483414506819034076094530977470040602488358170848173966685371245778296672966820162376160960341724765035612919023682686548728227647212232361580550035564550244268497067364207009435752813745553141938895561203783209796714845959992426098814175393456523702234714028499939517476739504357103322161532539984301028255481893278361897890181777928078883406228044478922988573175209435967354065436734599227197593842686353483240446687328392080929250142928730372067683382219695397524095101968026023119390883279901169425829262636310744902915049260938465448360605263235810285689637100332591671118826742150247986132704834173509892711836668754648234281849306766677530299799088776708898641496990253574141889202588653978339953312790310182801722897574732902910334204228183490044133339491416506673365401187413574289232757195535351119258211354904398766079820874336742623955248675768393355090375245901116548231580435460403832698119739670681201518202629368401429097392975873791976825073325543236397762684001886890756354296878413901179395753054492267123988742012063137247162483895049833761972237154414304541117239670268867878771635599099952719857369792132074652021636066260846893868398355037762263980140652136482076122816756712665051859038555728123909415518332569870754448471447383953562011660902635772809316900434702891029588304772750742218666002130239256091320289391790946404062460373530108702339404860186208001595392574940060926329825871160320565182934460995456240972909066952962200469479029451852860020880205951670315018510365891317924860085322785656111668161480715485357002917454219878419739395765964053166294661221949033208590674504450409141320915749815109007369291941314371521861551683248443299102561138151303647077477770007401607287649343070732791742245288946464429172029215207596972472884102916273845679130588325831622709401187584515645865345695329116176135194682387325766822351163338376251828640695372848841925533109156207116007543396127278574469615274500159754548798229801744342619864147719189796563681384882786875487257428793652300050038818019999668849599069359987909997590423878949933323935086113202556648185299598132144221825358227007914251512497770855571999724941663460666002529106905889790566092332979955481073969674172787506782982250360606401717295060759183411141294146945601916441493919965280453282446942966988820854329484002460343189339183661288870301497960488462287711426364815973617022831662425118247058384109636947754841356849510420441740380110980783941113186778994470961386459084156544637990913887776400452865516638350798412877983447826060902584588964300432917403531637223126390714183830785019869572219606704222532335851166950711224922637115002105867183517840374818743901688739819 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560630_0,cap_relativeHlawka320Band1BoxCap560630_1,cap_relativeHlawka320Band1BoxCap560630_2,cap_relativeHlawka320Band1BoxCap560630_3,cap_relativeHlawka320Band1BoxCap560630_4,cap_relativeHlawka320Band1BoxCap560630_5,cap_relativeHlawka320Band1BoxCap560630_6,cap_relativeHlawka320Band1BoxCap560630_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560630_0 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615682614077699953158239155829929785081953355728776131059929458926044977468759529936727551070156430956155785246947259428962544181321036292100394418822628714499848638032578054594922637170072750288078879128589744126497275497912341611813716645142657 (-7119083820326556784680567/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_1 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615162092201032792369206918960445054411820041266303948621776879364721240779004061204616121713968505465443399410421284078376030367990986085276922713925804690037619521292671773545184514220243621905677759315164491506787465417504026143785236485480577 (-1423611799726937411735637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_2 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615275318211734898007537478032013359974676146465332083598652705432867799405604125374068590725109517455572235173746491691670932301343464295233502737176976216204379285619475449214139512943725795434628362796535834864058121387793842562689057900433537 (-3559140953792384637119187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_3 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615030294728258441733949365007957847671738687715674462874286665016041826797673613301534893110364538019208330683648364846525478829488665392157633271649143948986725414467540350997673204461196422099453430094093857756595716191336542865353320530464897 (-7117799671751351135760189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_4 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615785056658811376843497567681504237538687266474903153781168034037414519913964565018719749819334896144503268133817028091501103631725886713316817761017212650100705162398673102582420106617872750115397461647468387094513852766643442166343821243797633 (-3559642926315605683919187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_5 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615179022706429228552817746811330834228272945578573935219932485717044528737358207704467492849662290458208756815200697772056127535471826659993347315194080307341384430519259296369573066022427622532395750695829041638158199442076807686776678272221313 (-142361844526281812007/34190000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_6 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615323817597961557413157519454110854378538938150935300029033040986605971742871311822643965623740752609604760859467289356352399685592715580808977132958958652792724494791751984243728980647609262465290636128786927826477575692566512441720448429797505 (-1779594342980881658429499/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_7 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615090515233605337394231464150125143151083267094906452731519473794191600141130669403110185220848108442314049654802659185641738205486865078228642614645264161323570851808113489986431811459970837466438214204506990115030100891062441306394237178200193 (-889739755797495553848249/213687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_8 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3599934691460159534527326863366176846679272488490047503294123419327393075101872230936709589189866501775401696447185266278500139519969617939114519703480016593528692853277944764469280079259448444096263105874480480133993748886868459493334185491525761 (-354403858979427104222547/85475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_9 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3616433208499232078142550886922343588693134335546443341284232037992788297256706768840307524967766467458768175806127918545189681367619405618216529510142761145916712791379628378986670032982360830196670524266935739089672352117368168117555043506401538 (-3560281003657626405119187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_10 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615820688860936527805123852846202581063372103678567176262791335103259155538142363434142968155663735339984078544298326713612019318018196473043812004255143286590302454481818364279714171716340427414593498238168475127778101265293856161610285073903874 (-1423871151081350551685637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_11 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3616981548498611328823905237377424213712245691003148626836278814176044793988133102308337519783814057821186081193673424508362230729311722133885847496680980244909998002121586561809775156114728018994177397406007055457732641790780117046860134788182274 (-1424328277242125920055637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_12 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3616228141008489393997555691275492183357586369443456151577970598222585431275493914988887997354613759637397245890036457816840186414916608910198076319197525705003810387834094810393273217887378045085032473960396552717405165070731649778321908968796418 (-1780039476219746919763497/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_13 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615718063951305975064532485560991658238103658199927862068651725196877734471898418690979169857337016677914548654717208232171581616727511294216111753501843053117695666288301359036876133905922824957882224969886655370210413470084668139334748145160322 (-444947103806103088835301/106843750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_14 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615556937633798728418695163139539463421039077525043475867287856102245960969436007865360581634642591124776037182195240544858379832501245222748978953037917783870895092293542801369711589710687089304868186856702581615494949992101979119244169038463106 (-45560553153429879/10940800000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_15 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3616156850557307003824287279370871797606223949619250681544926700538602372446388642907063145669394937440660596610632877515794479987803574636768871439432154027778953493533606715211788997840074501261126339787823523167655619288306013939685190640550018 (-3560008798634942403227781/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_16 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615916984366242759835928052497981293069892251327397590216952482513986011060546903923804975183743609493893534431125181521569838930338002404659255195251020778632358540514736091880902181649003003153170519744552062055133349966534575503515575306498310 (-3559772620477908212670777/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_17 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3612864492384141412343380216878380708015093571602058153814417214098665433378557784661783636806934381244639080895517175858388437176482725356748654456420464037423451431748730630047531137376843324640932688622223288161256017923620076912005365001957639 (-7113535124892773972540751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_18 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3616495538806020991016202713930925308689221312698971311996373519262307325726429798340522265444680365867722932715091443668781157837283369846724602312177606960139336041952123531895291866832426746646159161743663534625847462620291889710348794985459841 (-356034219050322010060047/85475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_19 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3607837148111857607489645964759437736197123532581941283929488819557433950553134187242168334856030800908211182855169576566104155902377199714327451983883946708747314496480754604351590155957816308475480680343266262684641150581678547363678314370859137 (-3551818385592993948865281/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_20 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3616246608282836818761836168923590237610488332815069861304494531417444136176333185508620065282707624844651269180261115213248223599439760999841590929625913642865324202862836041231272601296673851928116161045105814059059823217776654977216021912432898 (-7120194355436316507858747/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_21 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615963217669439814883629984030832486956305616298918249859691328655808109063775775565151958011403597317303320999433673520447604495952160369576167744482428282780827425077690607365995134336350345358543023861511373014232777796900920463269100731314438 (-7119636294079726159346313/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560630_22 : ReplayLeaf 157 8 := (decodeReplayLeaf 16 3615389742381280611698887867187143923300815824519461915160480554122393004875948945137436526556565277760339893833218322247080986504763363429007479262776476354832645114135129081978919815489674143235301503945346257977949219996826476367772054791991559 (-1779626787043696919327781/427375000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560630 : ChartTree 157 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_3)))
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_4)
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_5))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_7))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560630_8))
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_10))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_12)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_13)
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_14))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_15)
              (.leaf leaf_relativeHlawka320Band1BoxCap560630_16))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560630_17)))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560630_18)
        (.leaf leaf_relativeHlawka320Band1BoxCap560630_19))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560630_20)
          (.leaf leaf_relativeHlawka320Band1BoxCap560630_21))
        (.leaf leaf_relativeHlawka320Band1BoxCap560630_22)))

private def supportIndex_relativeHlawka320Band1BoxCap560630 {n : ℕ} (start : ℕ) (h : start+n≤157)
    (j : Fin n) : Fin 157 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560630_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560630.support (supportIndex_relativeHlawka320Band1BoxCap560630 0 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560630_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560630.support (supportIndex_relativeHlawka320Band1BoxCap560630 64 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560630_through157 : ∀ j : Fin 29, ((model_relativeHlawka320Band1BoxCap560630.support (supportIndex_relativeHlawka320Band1BoxCap560630 128 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560630 : ∀ j, ((model_relativeHlawka320Band1BoxCap560630.support j).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560630 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560630_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560630 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560630_through128 a
    rwa [hEq] at hValid
  by_cases ht157 : j.val<157
  · let a : Fin 29 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560630 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560630_through157 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560630_0_valid : leaf_relativeHlawka320Band1BoxCap560630_0.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560630_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_1_valid : leaf_relativeHlawka320Band1BoxCap560630_1.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560630_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_2_valid : leaf_relativeHlawka320Band1BoxCap560630_2.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560630_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_3_valid : leaf_relativeHlawka320Band1BoxCap560630_3.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560630_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_4_valid : leaf_relativeHlawka320Band1BoxCap560630_4.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560630_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_5_valid : leaf_relativeHlawka320Band1BoxCap560630_5.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560630_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_6_valid : leaf_relativeHlawka320Band1BoxCap560630_6.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560630_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_7_valid : leaf_relativeHlawka320Band1BoxCap560630_7.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560630_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_8_valid : leaf_relativeHlawka320Band1BoxCap560630_8.Valid model_relativeHlawka320Band1BoxCap560630 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560630_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_9_valid : leaf_relativeHlawka320Band1BoxCap560630_9.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560630_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_10_valid : leaf_relativeHlawka320Band1BoxCap560630_10.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560630_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_11_valid : leaf_relativeHlawka320Band1BoxCap560630_11.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560630_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_12_valid : leaf_relativeHlawka320Band1BoxCap560630_12.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560630_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_13_valid : leaf_relativeHlawka320Band1BoxCap560630_13.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560630_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_14_valid : leaf_relativeHlawka320Band1BoxCap560630_14.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560630_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_15_valid : leaf_relativeHlawka320Band1BoxCap560630_15.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560630_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_16_valid : leaf_relativeHlawka320Band1BoxCap560630_16.Valid model_relativeHlawka320Band1BoxCap560630 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560630_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_17_valid : leaf_relativeHlawka320Band1BoxCap560630_17.Valid model_relativeHlawka320Band1BoxCap560630 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560630_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_18_valid : leaf_relativeHlawka320Band1BoxCap560630_18.Valid model_relativeHlawka320Band1BoxCap560630 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560630_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_19_valid : leaf_relativeHlawka320Band1BoxCap560630_19.Valid model_relativeHlawka320Band1BoxCap560630 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560630_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_20_valid : leaf_relativeHlawka320Band1BoxCap560630_20.Valid model_relativeHlawka320Band1BoxCap560630 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560630_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_21_valid : leaf_relativeHlawka320Band1BoxCap560630_21.Valid model_relativeHlawka320Band1BoxCap560630 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560630_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560630_22_valid : leaf_relativeHlawka320Band1BoxCap560630_22.Valid model_relativeHlawka320Band1BoxCap560630 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560630) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560630_22 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560630 : tree_relativeHlawka320Band1BoxCap560630.Valid model_relativeHlawka320Band1BoxCap560630 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560630_0_valid,leaf_relativeHlawka320Band1BoxCap560630_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560630_2_valid,leaf_relativeHlawka320Band1BoxCap560630_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560630_4_valid,leaf_relativeHlawka320Band1BoxCap560630_5_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560630_6_valid,leaf_relativeHlawka320Band1BoxCap560630_7_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560630_8_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560630_9_valid,leaf_relativeHlawka320Band1BoxCap560630_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560630_11_valid,leaf_relativeHlawka320Band1BoxCap560630_12_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560630_13_valid,leaf_relativeHlawka320Band1BoxCap560630_14_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560630_15_valid,leaf_relativeHlawka320Band1BoxCap560630_16_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560630_17_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560630_18_valid,leaf_relativeHlawka320Band1BoxCap560630_19_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560630_20_valid,leaf_relativeHlawka320Band1BoxCap560630_21_valid⟩,leaf_relativeHlawka320Band1BoxCap560630_22_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560630 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560630.orders model_relativeHlawka320Band1BoxCap560630.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560630,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560630.orders model_relativeHlawka320Band1BoxCap560630.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560630.orders model_relativeHlawka320Band1BoxCap560630.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560630.caps j).Valid (263/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560630_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560630.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560630.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560630,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560630.signs i (model_relativeHlawka320Band1BoxCap560630.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560630 p (263/80 : ℝ) (527/160:ℚ) (527/367:ℚ) supportGridRelative527d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative527d160n64,support_relativeHlawka320Band1BoxCap560630,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560630 valid_relativeHlawka320Band1BoxCap560630
private def model_relativeHlawka320Band1BoxCap560631 : ChartReplay 64 84 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative527d160n64 (by decide) (527/367:ℚ) 246897875508931887475012679692737404430464285149990494021112163366445015083773735720965248764509153953543914755090886492760910781829978332265671109384467678866819938033638509574979463564384617146421031267980115146526361602593994066571628708268601139652425051433673807630632678429201913288370423797043497108502309964078415490335317788412903614321082619703593750861206831702278562852806461636438105000236256544984313418951206354863538088910229429323754954815239187309773324503726961521247351611719227104140851081830745918727615917517955002997476407574745464253662943319591059505990776115873773072182891745177223345118026613022640435490308144944617815990810802473810909254251934391400986023288333601817923116250507164853180908967498917837510041288120442877842730058001708174887492749600584458997976250593557975660584572834225176855712179302036440736636343296530115446662177608528888292556057678924420244585519464603641418942742200274811233320131483476162919720498426313494162037882147957658057657786028840218824967257002477767262035968440141486137625758180779627695212293327400364567975624477461414608224105985581529229680509957286852253249264025094132630649157828382557821896611521297950159239520187278860971344656745153128910715752508363061219137202426929779974300913455962094500060759865069556188343774287860069187954762119178354100165765754361542679753667288832410528310285444067535234035881178067040984097502156465013467096276931516998067229095357186743912444668976535072203508309168293466971362011071967233254513204687390943786375220518917549181115517709338255156196575882860261073033196317026439424160764221963071051008787231262584941805394488159944944781419742660562216731175319371614405773365428331720822315814546577397365835312529734708834692435461583503938716140053036038173032582857030691860856571669847504428296730155128555421333648781636543131722135019644174245141633279834770824150591708961970991429435599508234101150374379380198282022839959766331075616334983394154532705735376084062979127468657244032646431890248590360346716439871951734918591095756657868166112785130027115074091667349214564735170510760543902156977032866631715853055419361293020932416596256245449 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560630_3,cap_relativeHlawka320Band1BoxCap560630_0,cap_relativeHlawka320Band1BoxCap560630_2,cap_relativeHlawka320Band1BoxCap560630_1,cap_relativeHlawka320Band1BoxCap560630_7,cap_relativeHlawka320Band1BoxCap560630_4,cap_relativeHlawka320Band1BoxCap560630_6,cap_relativeHlawka320Band1BoxCap560630_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560631_0 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3616614156531518230842939296670977101180304694351975948454048715997372093106693958653064957551347431418292499593634853581668522934558508726844229574824224665353167200505792859291659447756120940046805656026394205500589839361944677645684568458604800 (-7120918102126362682160189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_1 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3615926491496196239759927593010418707576411720915833019632771534827134410439681583805197836452348775316552721942413233023153366073003711998820130616401182234751314873077080736316659223861541857745354022964572805991294955276514856447953125991592193 (-3559782029032227392369187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_2 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3612608633377210652127378545601854334952657698352521280678460752111598344088816281135351928888403281370352467759748925614679285847699642033396712701002046285753364098134282278666854592421758461104051682799517341116063760269036981281243252990496898 (-7113031381336663895410189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_3 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3615778076081201937055453633544660279111958051218804715685289606885892202139261781840918593620954863299220582517759643653734396759541868903097637114818647803486102895612303337606440515596513026371034991544264145850349305647685740932920144759435520 (-1423854366247780335285637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_4 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3616935419383139968483209951948131297657068323114689787137694672013164491137849363891741507890973999685341388257922066389771185487469004413913706296059696079909739808009696867443812687196355497033570149706772600710375552055989670768539546889576576 (-356077535475726033325047/85475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_5 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3615678993554238084486430093029950578211070067987086642353783360246029012358700154730708905117813263389332727821213358041016820628381194618856418607404464131034763240663099561023483457922059619396165026728657155756480451136526927951306106498789632 (-7119076772824510071460189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_6 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3616590297542375496222245535399404090617476446959740698555605301840618135764721999872715003236382280488453992689972145295584773411244113548382259498621564199618091911219633682083819579436446509909308080234477697377403777960585844464322075257024769 (-1780217751140362667116999/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_7 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3613941845559816484848742037090369909248680145417464608100410857733507278716284959665482359543617078597945642702433205633084068630094414221845437840772116813323594414639855845315008229911937866813890528385256387934432998231426344029555431753236610 (-3557828228509097276749279/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_8 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3616592798047788117526765765656668753451920668494303239965504581594307225215033855966174748900359690570418108395419864764915629345225586142687535788739456779039553418047465786981710963933031810071292705462389156492370872975290933846591612572565632 (-1780218987204848464540281/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_9 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3614151367075824058292888537489666438655265843264168399576903854045010178010034551542437603265645879553762919150695462498134611629072149797528312973857651820754910433807464585966697030188531775960243787363890496045074566307245056892162073052655872 (-1423213775313305554645637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_10 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3616990456549142437938773864963781368058154862484798939942314403481348945780766496974836974758282790358470478001063693728656473331190984516531164703972393725738788420532763984268737662669077275382387625145263613821087883763622143919662877286412544 (-3560829510086768474935189/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_11 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3615835587705684960529705993220533104081421345662090900769028943895079192462355747320708429196146103289100748098216855005668190693540186196206208844378591426637889837473737154665221339260665868065132190896496559175295490083389688404753537888489600 (-7119385021733863593340751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_12 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3611638880075060612664757223286792578547343196417286844191948718706664221148349434739973417789833745463308187167297046908275709414277660138320225971655077142618636006148737797896397902037364878681593586871349559972181506516273474737960770680729856 (-7111121936390934333558747/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_13 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3616382807687014836514688010590701937367672861629343509854238453620915073671024280398509336023421274395276376035854881857404572556884204037905518145836022835349505149237169746737443024972292068449516558169579586589832104768613789232000104524755200 (-1780115621905867876821531/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560631_14 : ReplayLeaf 84 8 := (decodeReplayLeaf 16 3615777763518025182837539550372947619144564485311481622020538401101918712837358551469618902480551133078274482407795627722434651772085073664465711754276939015924324972816794971055574232594570871766171923503379608490339782857823807174979765398151296 (-1779817793881456430965281/427375000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560631 : ChartTree 84 8 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560631_0)
          (.split 1 true
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560631_1)
              (.leaf leaf_relativeHlawka320Band1BoxCap560631_2))
            (.leaf leaf_relativeHlawka320Band1BoxCap560631_3)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560631_4))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560631_5)
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560631_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560631_7)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560631_8)))
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560631_9)
          (.leaf leaf_relativeHlawka320Band1BoxCap560631_10))
        (.leaf leaf_relativeHlawka320Band1BoxCap560631_11))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560631_12)
          (.leaf leaf_relativeHlawka320Band1BoxCap560631_13))
        (.leaf leaf_relativeHlawka320Band1BoxCap560631_14)))

private def supportIndex_relativeHlawka320Band1BoxCap560631 {n : ℕ} (start : ℕ) (h : start+n≤84)
    (j : Fin n) : Fin 84 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560631_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560631.support (supportIndex_relativeHlawka320Band1BoxCap560631 0 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560631_through84 : ∀ j : Fin 20, ((model_relativeHlawka320Band1BoxCap560631.support (supportIndex_relativeHlawka320Band1BoxCap560631 64 (by decide) j)).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560631 : ∀ j, ((model_relativeHlawka320Band1BoxCap560631.support j).witness).Valid supportGridRelative527d160n64 (527/367:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560631 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560631_through64 a
    rwa [hEq] at hValid
  by_cases ht84 : j.val<84
  · let a : Fin 20 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560631 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560631_through84 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560631_0_valid : leaf_relativeHlawka320Band1BoxCap560631_0.Valid model_relativeHlawka320Band1BoxCap560631 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560631_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_1_valid : leaf_relativeHlawka320Band1BoxCap560631_1.Valid model_relativeHlawka320Band1BoxCap560631 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560631_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_2_valid : leaf_relativeHlawka320Band1BoxCap560631_2.Valid model_relativeHlawka320Band1BoxCap560631 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560631_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_3_valid : leaf_relativeHlawka320Band1BoxCap560631_3.Valid model_relativeHlawka320Band1BoxCap560631 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560631_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_4_valid : leaf_relativeHlawka320Band1BoxCap560631_4.Valid model_relativeHlawka320Band1BoxCap560631 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560631_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_5_valid : leaf_relativeHlawka320Band1BoxCap560631_5.Valid model_relativeHlawka320Band1BoxCap560631 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560631_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_6_valid : leaf_relativeHlawka320Band1BoxCap560631_6.Valid model_relativeHlawka320Band1BoxCap560631 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560631_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_7_valid : leaf_relativeHlawka320Band1BoxCap560631_7.Valid model_relativeHlawka320Band1BoxCap560631 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560631_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_8_valid : leaf_relativeHlawka320Band1BoxCap560631_8.Valid model_relativeHlawka320Band1BoxCap560631 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560631_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_9_valid : leaf_relativeHlawka320Band1BoxCap560631_9.Valid model_relativeHlawka320Band1BoxCap560631 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560631_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_10_valid : leaf_relativeHlawka320Band1BoxCap560631_10.Valid model_relativeHlawka320Band1BoxCap560631 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560631_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_11_valid : leaf_relativeHlawka320Band1BoxCap560631_11.Valid model_relativeHlawka320Band1BoxCap560631 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560631_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_12_valid : leaf_relativeHlawka320Band1BoxCap560631_12.Valid model_relativeHlawka320Band1BoxCap560631 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560631_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_13_valid : leaf_relativeHlawka320Band1BoxCap560631_13.Valid model_relativeHlawka320Band1BoxCap560631 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560631_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560631_14_valid : leaf_relativeHlawka320Band1BoxCap560631_14.Valid model_relativeHlawka320Band1BoxCap560631 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560631) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560631_14 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560631 : tree_relativeHlawka320Band1BoxCap560631.Valid model_relativeHlawka320Band1BoxCap560631 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560631_0_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560631_1_valid,leaf_relativeHlawka320Band1BoxCap560631_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560631_3_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560631_4_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560631_5_valid,⟨leaf_relativeHlawka320Band1BoxCap560631_6_valid,leaf_relativeHlawka320Band1BoxCap560631_7_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560631_8_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560631_9_valid,leaf_relativeHlawka320Band1BoxCap560631_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560631_11_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560631_12_valid,leaf_relativeHlawka320Band1BoxCap560631_13_valid⟩,leaf_relativeHlawka320Band1BoxCap560631_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560631 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(527/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560631.orders model_relativeHlawka320Band1BoxCap560631.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560631,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560631.orders model_relativeHlawka320Band1BoxCap560631.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560631.orders model_relativeHlawka320Band1BoxCap560631.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560631.caps j).Valid (263/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560630_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560630_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560631.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560631.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560631,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560631.signs i (model_relativeHlawka320Band1BoxCap560631.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560631 p (263/80 : ℝ) (527/160:ℚ) (527/367:ℚ) supportGridRelative527d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative527d160n64,support_relativeHlawka320Band1BoxCap560631,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560631 valid_relativeHlawka320Band1BoxCap560631
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (263/80 : ℝ)≤p) (hb : p≤(527/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560630 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560631 p ha hb X h he ht

#print axioms solution
