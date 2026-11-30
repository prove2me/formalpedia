-- Prove2me | solution 1 for Hlawka320.b1r56p1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:22:05.193131+00:00
-- url     : https://prove2.me/submissions/1498bcad-bfc7-4101-bab7-d65a928c7923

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

def gridExponentsRelative521d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226280651253, 10226280651256), (10454109554765, 10454109554768), (10683473604258, 10683473604261),
  (10914359999038, 10914359999041), (11146756232457, 11146756232460), (11380650080989, 11380650080992), (11616029593847, 11616029593850),
  (11852883083131, 11852883083134), (12091199114465, 12091199114468), (12330966498088, 12330966498091), (12572174280373, 12572174280376),
  (12814811735757, 12814811735760), (13058868359040, 13058868359043), (13304333858052, 13304333858055), (13551198146640, 13551198146643),
  (13799451337992, 13799451337995), (14049083738239, 14049083738242), (14300085840350, 14300085840353), (14552448318292, 14552448318295),
  (14806162021437, 14806162021440), (15061217969207, 15061217969210), (15317607345948, 15317607345951), (15575321496011, 15575321496014),
  (15834351919039, 15834351919042), (16094690265443, 16094690265446), (16356328332060, 16356328332063), (16619258057979, 16619258057982),
  (16883471520539, 16883471520542), (17148960931476, 17148960931479), (17415718633215, 17415718633218), (17683737095313, 17683737095316),
  (17953008911024, 17953008911027), (18223526793998, 18223526794001), (18495283575103, 18495283575106), (18768272199354, 18768272199357),
  (19042485722964, 19042485722967), (19317917310490, 19317917310493), (19594560232087, 19594560232090), (19872407860853, 19872407860856),
  (20151453670270, 20151453670273), (20431691231728, 20431691231731), (20713114212137, 20713114212140), (20995716371621, 20995716371624),
  (21279491561280, 21279491561283), (21564433721036, 21564433721039), (21850536877545, 21850536877548), (22137795142173, 22137795142176),
  (22426202709047, 22426202709050), (22715753853154, 22715753853157), (23006442928516, 23006442928519), (23298264366409, 23298264366412),
  (23591212673641, 23591212673644), (23885282430887, 23885282430890), (24180468291071, 24180468291074), (24476764977796, 24476764977799),
  (24774167283824, 24774167283827), (25072670069600, 25072670069603), (25372268261816, 25372268261819), (25672956852024, 25672956852027),
  (25974730895284, 25974730895287), (26277585508849, 26277585508852), (26581515870895, 26581515870898), (26886517219283, 26886517219286),
  (27192584850349, 27192584850352)
]

def supportGridRelative521d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative521d160n64[i.val]!⟩

theorem supportGridValidRelative521d160n64 : supportGridRelative521d160n64.Valid (521/361:ℚ) (521/361:ℚ) := by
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
private def cap_relativeHlawka320Band1BoxCap560010_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560010_0_valid : cap_relativeHlawka320Band1BoxCap560010_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560010_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560010_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560010_1_valid : cap_relativeHlawka320Band1BoxCap560010_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560010_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560010_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560010_2_valid : cap_relativeHlawka320Band1BoxCap560010_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560010_2) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560010_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560010_3_valid : cap_relativeHlawka320Band1BoxCap560010_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560010_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560010_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560010_4_valid : cap_relativeHlawka320Band1BoxCap560010_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560010_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560010_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560010_5_valid : cap_relativeHlawka320Band1BoxCap560010_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560010_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560010_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(155415633119/156250000000:ℚ),(2421617/100000000:ℚ),(2421617/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560010_6_valid : cap_relativeHlawka320Band1BoxCap560010_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560010_6) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560010_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560010_7_valid : cap_relativeHlawka320Band1BoxCap560010_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560010_7) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560010 : ChartReplay 64 168 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative521d160n64 (by decide) (521/361:ℚ) 114430427666716406591266861479991499380483367446248536762523865498000507533779878404551702658651437096480842059943792703155014504395063915339236632242066305951477666480139797375742023671255486919738410075923829011288200870618819317363502677499841199600180440371212239462677515501469935310973302981272467967536846993202431474415595023555539218576293898326086963337070721928872948066948041016137003051953747608230272385891389038867692532484595412326534356458771381489540214851256431518178870586357116402408146682544878852574741313001286791826492221721494206475394039353979171116043849105193234202692624441069373825540424633715554566426887282907727687604451801900085594490851592139143859891840434216298427402812374089437491028674766186643114897882350551604846834609409268973574820048215372962115858791673146524245034197333983095281537893784065177052852504779021789263781023062149912284268737760888129015744711809961044513459261262116829330063924799786542625562176138734029600595708509458863828076924780998176932519507854097339337818374183802891665713863367305702613809857999848664008697959499209773366659702842402447325147049770663679816255541260137180943297960599994898471249418697123532792222945547497213453139116887096818511536484956293980313751598738258070220484299757412528904756134399877133697585240219104922940245497610212089387441465286931779498735728573856448099640517290304927962056509938510728959163365341306743440668952811819544715853609578955280085898370805443070492350785496181417119283425863034795591181783987452241898015654944694322497218121071193484124209749407795028927068902736925316369720761017345302257233373182749425575833351222679043308090365927897799577320549573977748270853914983947976576870073818304116354177844575226469416403017176033038558295388913111984958100690794572575448165822012064454156765814305935757139914005500925695945013333053233260762919561983217420774878480695139391800133344460368330033065407502464536251941598291767035875602146852318491589620406558413295934900996189116108861386729330536196272715751948117709065070791926269891577393135724770560340021992465430112618243395371083760975067722257580406794125762461964374536157037334561387635549722525652460356193261311252959764403170279640424678249833446148828165698620390553044547675123583061022755369875602665330990465718146459368870141953958974474511416158799896507042521432391710944475790358296531900208740633253474307539793260546718769690542428412645126800351204169735373309781792358243153690188887778284993586924323635393167250075766930639823729098833378822107289332198535964855438868241314105707588821058541575072308304752490473612243159561993582370670669622400438557653069876857942608962621723461091758694613464625890877167035533145797865275644870980009239343894229916855982357463161214910364834105593093383680718676415207198559698292762053742072849935733708398867687817560822721487869238645778657978820478915668828694963785438698188170676461847438706226574863574721330481962066066519417326301790073105189263939448706037561839710622248432609399900345842178301319821377000316502801409798786535706509167719758708613825274076902231266590607482218951911581323432207210279005982618082506026293754407532527080661263787958501418387204088369897676693802845745866152095805086734959337920674154765609488119907921961746466598709135626288029868942807191562465210017003357626515368128696179826761907803629047386197782295622858884011386455653093258215966610120670874711825888888257927566049413534688410974571241773190098789434577558436648252439410419997820646257584955454438297588338734848398349089802252944612754698908689680869879573658465497993936137156652538041168531726771034594585500990627537881991707615607130750939218804632906153173336565578946121765032722449836382422347081408874402371176432240452635971952071387452818595778626563631770962952530443142281595516232012357738766623071656385101648655232651676993427785005760749074605392022544242417611302143008245980281811217790419000993566835350649150109469961598748455199454243301453815138130928061255913684998812319638852771971213880229449308795155982885928426708895330726370435972070814216387349799912502128684549407149770393979057803845923067408824691067904834203308030746988929404913869414147317993649657329582308639429716324356942431660256587782582356219023158927062813044791328979586751416266224107045269552 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560010_0,cap_relativeHlawka320Band1BoxCap560010_1,cap_relativeHlawka320Band1BoxCap560010_2,cap_relativeHlawka320Band1BoxCap560010_3,cap_relativeHlawka320Band1BoxCap560010_4,cap_relativeHlawka320Band1BoxCap560010_5,cap_relativeHlawka320Band1BoxCap560010_6,cap_relativeHlawka320Band1BoxCap560010_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560010_0 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3546305492333183355171296331204815523660627211749362011895966747310185730015433774884459992721002943530195706657213952729060936851199099757655788070236552984625727467372556648267790044837647561491477929081580546425961379749948820280520945383444609 (-1021129578606615159/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_1 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3545575058236537930529791327599035090694483286619475851143981464418375783496074757761814244189110964053260577005346796218593881718968622775636930393396022810408052830576328355646445750149278440721465943598910384040099968280466730544479438310015105 (-2041838517858868953/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_2 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3546235556322432398205020769544619533208035743470220749173330388945839888952952169287551221607245538825712999182807674224605880597284003166978956804355368338479422602392510284591092986056183522175996932883454087278627260128047613962913578444861569 (-1021109417751207093/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_3 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3545536482731166412926401274177714205238783371668568717474404521054921569359800344559776360659652302127431800589189247465871141997878138094816277711272385694606197619773261755920292713572197673839813214480884639842201100139084125182169055934333057 (-2041816294285679097/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_4 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3545672786323070184783644053841611220986101559512350657338256901764224699206169643626318828983012209927085262729631969960092086970342254136765335736826168987976413522517575916510536857942252333835388726591089366408383003637586588147079090043199617 (-1020947388379438509/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_5 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3545419453868483266785352611949423219079683280719975629569404998316233959818345673783177197142076874605807582648316036189425921920623380278763347157639400124649196781155256192405978263492349982150258909555930568988002915469596659261642988771242113 (-2041748900773480389/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_6 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3545700682586576089654720979248832559898439808483154080918048260783750826111756142953959364244255185952694823157080555666981836157153016199499130417618659620833162688280013095405478148718787204665960883791671781217280782852285913986981117485539457 (-10209554170256949/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_7 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3545420209229493584729440351537551373031794880559451518986220957650267315782282852206404681256190646133006401589662052545554001022082275536225072528153291338005052130618264980634478248604058219301948519351049809252923577225753213843323106544488577 (-2041749342563237229/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_8 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3532088894858313196785633451360595929871970967422998295817590707246410795691509297171863876991967322088657584434639348309806720175521947587015263676193011192290337973244145688694347322335590444074328835160810491917278520304257030401297113885520001 (-508518013442466513/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_9 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3546923559967862733096326737533482872724459819265606688762037539860753054567123182595681667984439493083517388699357767871005246987988040569477178403558451444406769350032468097908792134360588847400308457432322240927932090368526409444244284804137218 (-408523028950022457/100000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_10 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3546222011918115810299535260234749788111171859773595099819965647700550289204035102887764504770261119288084046700895207543055772031510351945810278405809128472183972135259972717137628833947682704522938718034677205491881668147162811331976719956672770 (-2042211060882146721/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_11 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3547286966754454242020645527909256805225235306687996396881526172566745370302892503921897957736475177292536006573736015133804346363999910203937698919913968846553162868574471220108796841763651845701187290904874829305125156130390702765511288704696578 (-255353047210372803/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_12 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3546569347748047193944776153627044177659870969816647601250632581128568338508469758358317326172708780126323268713726086544288533684081640215003530818340110915590404847804207319807965335208496152624664363230486055856527795307443826198584066373288194 (-2042411056597123737/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_13 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3546025539914727935277118380068516282004037663906855676584827031409336204673224924088564425544512450504272792257716957773973882465819201149287508205022368759149983915208368475674908658260662309386558318306192307748475187935521404784054431983685762 (-1021048956814397349/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_14 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3545966986412989211964099121665187745765274609295421152140350213600270087813224117862373158767455461398203401379414822913587925385144406591602589457746004014063213767194976907303840503601437977233716135728466264753115756187263207613179278481654022 (-1021032097974287859/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_15 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3546254700816995795205223422798702507381694225717635207346182311327470808448897336259688298903538495096685553430642345240440747523031496960615283385534742750865808346555564931736467516454603306362013865652376073367319264357832800589570807092482178 (-2042229883355963529/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_16 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3546127461557211788879397231313435653768496617552069697554547784361391804147622072037999581649002140018457412578376654048593637516759073297572792387777983659963944020916829592967775926816303524873386616493949805437094952326373662732911501056450690 (-2042156668462568631/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_17 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3547522665436497909260585464593140532578709542360109967962489020310379332354003229992781569491052487096291270099133065216616750984904661231724519922444054276320687396996960015198867563862761801407255544395185403932950925912346915262805136564781319 (-2042960072200148433/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_18 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3547012536285451530212548501030240752637038662749876078198479408348546508765418766983739619131545402826223771973265427221922186687263698311874980155962381959087406958138257611333056723477135282589473594190054221567326396230171354155982703855739009 (-40853326089698259/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_19 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3532177558612725780086685306927697444913777800308489004579931369224982378029305820146575553799766359377811466852894939201927819545728222682740744979656943703728693147188182470917877460122108843472468228187250986727180463118718365855053377613926529 (-2034123091867761417/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_20 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3546647696917633340595404649282102423043615968266357756265845550327889461105070145752597556273242527660255972635163937485923515631782679572865348911143379196976764728658812257978942046765279056539080951847986037671598948342089514014311485716791554 (-1021228102197965649/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_21 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3546157910419993416391992739210064977704631547506620290918557553660665092353509722371368173375653152244509244524655002092961123533233455417429412898128570273308238117632327487772445172723592946636195824355337693236581845155604949674934757955543170 (-1021087071422917701/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560010_22 : ReplayLeaf 168 8 := (decodeReplayLeaf 16 3543138159430634487237281912767982488738900657388061718681017602893851360161799579276838382249522553874133650072630331044948141064399327221621674384551610958033915289164605473671230412945541331119196447076570991886911175337333485963563717854724359 (-510108776645494737/125000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560010 : ChartTree 168 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 true
        (.split 2 false
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_3)))
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_4)
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_5))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_7))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560010_8))
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_10))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_12)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_13)
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_14))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_15)
              (.leaf leaf_relativeHlawka320Band1BoxCap560010_16))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560010_17)))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560010_18)
        (.leaf leaf_relativeHlawka320Band1BoxCap560010_19))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560010_20)
          (.leaf leaf_relativeHlawka320Band1BoxCap560010_21))
        (.leaf leaf_relativeHlawka320Band1BoxCap560010_22)))

private def supportIndex_relativeHlawka320Band1BoxCap560010 {n : ℕ} (start : ℕ) (h : start+n≤168)
    (j : Fin n) : Fin 168 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560010_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560010.support (supportIndex_relativeHlawka320Band1BoxCap560010 0 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560010_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560010.support (supportIndex_relativeHlawka320Band1BoxCap560010 64 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560010_through168 : ∀ j : Fin 40, ((model_relativeHlawka320Band1BoxCap560010.support (supportIndex_relativeHlawka320Band1BoxCap560010 128 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560010 : ∀ j, ((model_relativeHlawka320Band1BoxCap560010.support j).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560010 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560010_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560010 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560010_through128 a
    rwa [hEq] at hValid
  by_cases ht168 : j.val<168
  · let a : Fin 40 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560010 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560010_through168 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560010_0_valid : leaf_relativeHlawka320Band1BoxCap560010_0.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560010_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_1_valid : leaf_relativeHlawka320Band1BoxCap560010_1.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560010_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_2_valid : leaf_relativeHlawka320Band1BoxCap560010_2.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560010_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_3_valid : leaf_relativeHlawka320Band1BoxCap560010_3.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560010_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_4_valid : leaf_relativeHlawka320Band1BoxCap560010_4.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560010_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_5_valid : leaf_relativeHlawka320Band1BoxCap560010_5.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560010_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_6_valid : leaf_relativeHlawka320Band1BoxCap560010_6.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560010_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_7_valid : leaf_relativeHlawka320Band1BoxCap560010_7.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560010_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_8_valid : leaf_relativeHlawka320Band1BoxCap560010_8.Valid model_relativeHlawka320Band1BoxCap560010 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560010_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_9_valid : leaf_relativeHlawka320Band1BoxCap560010_9.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560010_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_10_valid : leaf_relativeHlawka320Band1BoxCap560010_10.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560010_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_11_valid : leaf_relativeHlawka320Band1BoxCap560010_11.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560010_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_12_valid : leaf_relativeHlawka320Band1BoxCap560010_12.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560010_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_13_valid : leaf_relativeHlawka320Band1BoxCap560010_13.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560010_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_14_valid : leaf_relativeHlawka320Band1BoxCap560010_14.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560010_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_15_valid : leaf_relativeHlawka320Band1BoxCap560010_15.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560010_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_16_valid : leaf_relativeHlawka320Band1BoxCap560010_16.Valid model_relativeHlawka320Band1BoxCap560010 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560010_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_17_valid : leaf_relativeHlawka320Band1BoxCap560010_17.Valid model_relativeHlawka320Band1BoxCap560010 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560010_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_18_valid : leaf_relativeHlawka320Band1BoxCap560010_18.Valid model_relativeHlawka320Band1BoxCap560010 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560010_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_19_valid : leaf_relativeHlawka320Band1BoxCap560010_19.Valid model_relativeHlawka320Band1BoxCap560010 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560010_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_20_valid : leaf_relativeHlawka320Band1BoxCap560010_20.Valid model_relativeHlawka320Band1BoxCap560010 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560010_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_21_valid : leaf_relativeHlawka320Band1BoxCap560010_21.Valid model_relativeHlawka320Band1BoxCap560010 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560010_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560010_22_valid : leaf_relativeHlawka320Band1BoxCap560010_22.Valid model_relativeHlawka320Band1BoxCap560010 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560010_22 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560010 : tree_relativeHlawka320Band1BoxCap560010.Valid model_relativeHlawka320Band1BoxCap560010 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560010_0_valid,leaf_relativeHlawka320Band1BoxCap560010_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560010_2_valid,leaf_relativeHlawka320Band1BoxCap560010_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560010_4_valid,leaf_relativeHlawka320Band1BoxCap560010_5_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560010_6_valid,leaf_relativeHlawka320Band1BoxCap560010_7_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560010_8_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560010_9_valid,leaf_relativeHlawka320Band1BoxCap560010_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560010_11_valid,leaf_relativeHlawka320Band1BoxCap560010_12_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560010_13_valid,leaf_relativeHlawka320Band1BoxCap560010_14_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560010_15_valid,leaf_relativeHlawka320Band1BoxCap560010_16_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560010_17_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560010_18_valid,leaf_relativeHlawka320Band1BoxCap560010_19_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560010_20_valid,leaf_relativeHlawka320Band1BoxCap560010_21_valid⟩,leaf_relativeHlawka320Band1BoxCap560010_22_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560010 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560010.orders model_relativeHlawka320Band1BoxCap560010.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560010,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560010.orders model_relativeHlawka320Band1BoxCap560010.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560010.orders model_relativeHlawka320Band1BoxCap560010.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560010.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560010_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560010.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560010.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560010,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560010.signs i (model_relativeHlawka320Band1BoxCap560010.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560010 p (13/4 : ℝ) (521/160:ℚ) (521/361:ℚ) supportGridRelative521d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative521d160n64,support_relativeHlawka320Band1BoxCap560010,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560010 valid_relativeHlawka320Band1BoxCap560010
private def model_relativeHlawka320Band1BoxCap560011 : ChartReplay 64 83 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative521d160n64 (by decide) (521/361:ℚ) 3018364124048355738292000715813687048994144576730252622077406701664785886626052348503931594151455535048478599795838443453419480924227653699653919393105494836408154714089266214127197048139231653204290162767793577138022480062472765912700996352090970810721506640248642625661019371881666961783185634160884993067345382567408852889539633202946848380745629980967048926580904077361894725050443966953331086835396541510046604765418326215475733714306681066574357721012205930959137525391468911558726855924680692537061391672263031094296455077763678179971229127104356417589866504347458036086875070309821917685256937938925855535933793264527062773412050023523803684643483741221906469459600069682293995351093037304699188189083246430425238934227115456043334850090857639806308881406659213250511951793467858837982959889356603740616892605402623610215825678352122638471020416143248250339772224547365089684370218811472552760724608316517633459095401979285245994943567768390278094692188707052013752641326994315397323817181596697007053008035801161268454164614425069629930446602918725486241096423917385927267262863688656566402879774973884494202656115771488105233538468711478427296348912134230505353293146914210108856672525595199663865082065486577496049667658015622146013537348646658780157881649641939980678656562994166021310346868062606842616855669282075240044791745515028907826168392258353405067616798734236970380563577160323615306808428822486316251336906210235663231783988696140294813577335035306166985887916192799691857161787041391441467350602156471155672369645611075084970454728988211596499598966398680936175422487659766834436599490036343877551892676176267183848795433683761805112565747451924849362182103460429491413858652630351202584071721408037412053831782167020745556562047222269677749961163848366171711246950466262871588599479736078135149256905797477444298073787578439661698032902413251381064862216759904870806885076603507692949487062824813259825040887217698469873227303607344280014943956513952823971501402273892675224983890432686268169836607525569096405767576335037848004790764931424126203341298046907290275999386623987735726761277340460395274266762173451188165816653 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560010_3,cap_relativeHlawka320Band1BoxCap560010_0,cap_relativeHlawka320Band1BoxCap560010_2,cap_relativeHlawka320Band1BoxCap560010_1,cap_relativeHlawka320Band1BoxCap560010_7,cap_relativeHlawka320Band1BoxCap560010_4,cap_relativeHlawka320Band1BoxCap560010_6,cap_relativeHlawka320Band1BoxCap560010_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560011_0 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3547339060617211322102488596368540639646865922800371305582459018922523080734405069503295785468661029585884189547633784806753161303161346099639846189912565680822927354853539486517606950787250252395063276761778439995329408289576163715916387856908544 (-2042854374875534621/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_1 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3547539387566442924351429942066444759515513303486108928370608966617106367782359396693090254532544559832009500727236072091684318053895644407841254211451257509398980446778568886007731207811156092375811862805343330140565111551915045333432588185075968 (-510742430202798117/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_2 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3546035411701720746691299784323749741451694592504983293932469385435617047327572268394087787730845598133901267643778884482739443962371285294876785250088632086043810832488434260600804855235981500082666680485272043989821530820082972068526093649543424 (-10210517877414561/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_3 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3546719404119718377561018988856500576075684399313798404195128425682405157498757730735229923330650827658584250478730941161148092183943898050001677780082401079146701900507309541722704181702669921153131111639333342425012196710496189722856208487018624 (-204249746829653409/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_4 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3545770488362670265391814673432119719918270170371795604188017133687852780753672018244810034033870507485364812902812464143719668621752979768943754285562590258077880939138671691821325873674698950098175021841350681767036958252820448311392623363588352 (-816780408953307/200000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_5 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3546910875112281267798893675187458342414484293288492132844780405176770835603670280347609356136285590659128624238537149088324656917987750299773010440977114240460463911463383318183353767439560176833062564407192666365833107256389775311225233231544577 (-510651943808019367/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_6 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3543818531325170776198003343715714364118830797267781868228605325104643197339582136836733824261482103433270523744127631329758790639058560543327836873727114554565719693044660290223900286836707909092788889384867475618040024380500535562924378696077442 (-510206731086105537/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_7 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3547249511267132334139679348248705518939243260152020535906995784647066833971016035923451859352304505968842819374848066344541388037674524275980332049245309126476586223940135699217272313450800565676022010628346645626481091709089145408163783107776640 (-2042802809445356571/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_8 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3545138980511400121774730909416071789300020876394490213207989859054761152751841575204433052011595917506734828758559745385303917841762861446428420580967547942182490234154312278657024589432443466153920119517734404319472353796614994716025973203239168 (-40831747157208273/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_9 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3547325047368130179087675906692857501009205333611574709443919667651617640117344592945577721516863012001043362586360478998640835508937168173819026246802827545798830301129361292946312663175366248284966653282568212447548514154253369026736324618715392 (-5107115753097753/1250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_10 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3545446646864842673439417404574869144376052043205178106103190615603322118643331748278944899041914718159642991870720584669256359413858859621785787660857359428877986471233846433701315683482031219324488011725623251565127377963481449566420122486759552 (-2041764582339862167/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_11 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3541627124847508876908154358826367184837056893315018111041374085969088016765185372068429108305247356427383671292053547939709372120104933867724019203561192788530540895696549206952598888653988274388450404447069608089331379823624646669562804640645376 (-2039564963751833523/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_12 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3546579063253451860066378796599848929534053553974136642716254920796520495973311578498280232623196674918288994700234561405847330988604667144879046460024459551883123023911369056759587132634328290144659505856540726118074364693826403803702999147315456 (-1021208329900568001/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560011_13 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3544755778056961274508459433297399641926134372925529968257690976552703475607321587833742443351394758252040474647919159915572424606045862610712970756170266730495127780054405297211438086631971532791627478041732073621120560976141162120905097128968320 (-1020683331156842301/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560011 : ChartTree 83 8 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560011_0)
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560011_1)
            (.leaf leaf_relativeHlawka320Band1BoxCap560011_2)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560011_3))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560011_4)
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560011_5)
            (.leaf leaf_relativeHlawka320Band1BoxCap560011_6)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560011_7)))
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560011_8)
          (.leaf leaf_relativeHlawka320Band1BoxCap560011_9))
        (.leaf leaf_relativeHlawka320Band1BoxCap560011_10))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560011_11)
          (.leaf leaf_relativeHlawka320Band1BoxCap560011_12))
        (.leaf leaf_relativeHlawka320Band1BoxCap560011_13)))

private def supportIndex_relativeHlawka320Band1BoxCap560011 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560011_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560011.support (supportIndex_relativeHlawka320Band1BoxCap560011 0 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560011_through83 : ∀ j : Fin 19, ((model_relativeHlawka320Band1BoxCap560011.support (supportIndex_relativeHlawka320Band1BoxCap560011 64 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560011 : ∀ j, ((model_relativeHlawka320Band1BoxCap560011.support j).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560011 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560011_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560011 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560011_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560011_0_valid : leaf_relativeHlawka320Band1BoxCap560011_0.Valid model_relativeHlawka320Band1BoxCap560011 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560011_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_1_valid : leaf_relativeHlawka320Band1BoxCap560011_1.Valid model_relativeHlawka320Band1BoxCap560011 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560011_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_2_valid : leaf_relativeHlawka320Band1BoxCap560011_2.Valid model_relativeHlawka320Band1BoxCap560011 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560011_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_3_valid : leaf_relativeHlawka320Band1BoxCap560011_3.Valid model_relativeHlawka320Band1BoxCap560011 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560011_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_4_valid : leaf_relativeHlawka320Band1BoxCap560011_4.Valid model_relativeHlawka320Band1BoxCap560011 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560011_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_5_valid : leaf_relativeHlawka320Band1BoxCap560011_5.Valid model_relativeHlawka320Band1BoxCap560011 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560011_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_6_valid : leaf_relativeHlawka320Band1BoxCap560011_6.Valid model_relativeHlawka320Band1BoxCap560011 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560011_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_7_valid : leaf_relativeHlawka320Band1BoxCap560011_7.Valid model_relativeHlawka320Band1BoxCap560011 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560011_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_8_valid : leaf_relativeHlawka320Band1BoxCap560011_8.Valid model_relativeHlawka320Band1BoxCap560011 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560011_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_9_valid : leaf_relativeHlawka320Band1BoxCap560011_9.Valid model_relativeHlawka320Band1BoxCap560011 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560011_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_10_valid : leaf_relativeHlawka320Band1BoxCap560011_10.Valid model_relativeHlawka320Band1BoxCap560011 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560011_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_11_valid : leaf_relativeHlawka320Band1BoxCap560011_11.Valid model_relativeHlawka320Band1BoxCap560011 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560011_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_12_valid : leaf_relativeHlawka320Band1BoxCap560011_12.Valid model_relativeHlawka320Band1BoxCap560011 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560011_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560011_13_valid : leaf_relativeHlawka320Band1BoxCap560011_13.Valid model_relativeHlawka320Band1BoxCap560011 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560011_13 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560011 : tree_relativeHlawka320Band1BoxCap560011.Valid model_relativeHlawka320Band1BoxCap560011 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560011_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560011_1_valid,leaf_relativeHlawka320Band1BoxCap560011_2_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560011_3_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560011_4_valid,⟨leaf_relativeHlawka320Band1BoxCap560011_5_valid,leaf_relativeHlawka320Band1BoxCap560011_6_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560011_7_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560011_8_valid,leaf_relativeHlawka320Band1BoxCap560011_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560011_10_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560011_11_valid,leaf_relativeHlawka320Band1BoxCap560011_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560011_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560011 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560011.orders model_relativeHlawka320Band1BoxCap560011.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560011,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560011.orders model_relativeHlawka320Band1BoxCap560011.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560011.orders model_relativeHlawka320Band1BoxCap560011.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560011.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560010_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560011.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560011.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560011,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560011.signs i (model_relativeHlawka320Band1BoxCap560011.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560011 p (13/4 : ℝ) (521/160:ℚ) (521/361:ℚ) supportGridRelative521d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative521d160n64,support_relativeHlawka320Band1BoxCap560011,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560011 valid_relativeHlawka320Band1BoxCap560011
private def cap_relativeHlawka320Band1BoxCap560012_3 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(156000976221/156250000000:ℚ),(780377/50000000:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560012_3_valid : cap_relativeHlawka320Band1BoxCap560012_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560012_3) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560012_4 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9951707531957/10000000000000:ℚ),(3286351/100000000:ℚ),(142449/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560012_4_valid : cap_relativeHlawka320Band1BoxCap560012_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560012_4) (p:=(13/4:ℚ)) (caps:=![⟨(4337646283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560012_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560012_10_valid : cap_relativeHlawka320Band1BoxCap560012_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560012_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560012 : ChartReplay 64 122 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative521d160n64 (by decide) (521/361:ℚ) 65724927900454157963877523908564821667037806280939640374392311026283498301702638031522226262809821730596669013590381823832312765073260646944857537884978450844854008835686157893136203138241489977707517589951419105511739882958503714706017169675268466241420374180984094588282660110755338973099445461544651134573482995104237784456873158484079948657434758643421167843609068212755897279551223384942064358742828962733601114911709167507820060175746203578218103823664857607339390136489586351394711107775186335015988255553411706117294791432503194431366099256828349319979547141510328037102111986840704139232838599002095075111077850847389381093301104574833746278283790308218086215392326556900590697338613173773694740571017048627655848497477280424411011011412302868570967447233207991769568588331104164930441969038821430754065208187531768199653153628866719005144367118088194590007091509544787828381168845335673802130894245740378421686724028720458541933067721383583756244914441305284131213532834368792111317011390746634530770280661244149730694255274006917681584282431186391739605207777152076096466636020064289149905239843162639049379063417846809202713146466173007403278214789936176007083518700683019675827577592219331830063575481034160377576737304675525059214977001609223675220866242353882720206207363539822572401415408844793798956694356228104083718803787400971764036766595895498232220860873401772034420971381174854478380303567490021778635720839963643538783649763216487444661513129854203931219325540185263615571999489583896705759626532586362628656440117138042321395447622343610233889031131028420607567286702658344650497851769282083971493789980986648034592507514596330409845569800188969084306835594975064214620259926534452574898531085079504867776574908371696853081988960715292830702256972336305919668757531114540640276403596342498843448277549548842033187916457852690537882208460454704587551042220760334258503854058153649875227785645091304357336829548592148922087024162742049792725958843473638592186579683475188608723707528137188384444107511663743762777243858988416417662693984854997792098419713833958999247123866707286901996255611749765979467062702633591991891735354402301177466189824921252260251604726400756211940996294986067158789678312218299797745762363273842892912011175105403594827178961196949668552633409342293526898828985355276712829217078675129448233976752822218832209828706217754920934058780176086872974775875630674559304624176885598785339188707662289446369412876325541750858188012790200176809223544617855530804765276270562723244587202941844597868939234587629699405060486143707374028711470250385561020858295348125796528251020093457929985761827350894274415273926159253113143773696834434396454769930260160501809635286867370478627096961209978444811658287421766271227162139650223371336235074370267995533271925314809791064628307612009577570701222981217851078169562936036713466279454906315702927087558651176840746702807339591503298429384770607553323686398682731890632218940210409572843867367994830838894986386236392977793499024699069210058502523859386889194110160266461348432475354789715435282421080500352269935981326780051622574204631416524540526257536207644842086252059 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560010_3,cap_relativeHlawka320Band1BoxCap560010_0,cap_relativeHlawka320Band1BoxCap560010_2,cap_relativeHlawka320Band1BoxCap560012_3,cap_relativeHlawka320Band1BoxCap560012_4,cap_relativeHlawka320Band1BoxCap560010_1,cap_relativeHlawka320Band1BoxCap560010_7,cap_relativeHlawka320Band1BoxCap560010_4,cap_relativeHlawka320Band1BoxCap560010_6,cap_relativeHlawka320Band1BoxCap560010_5,cap_relativeHlawka320Band1BoxCap560012_10]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560012_0 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3546337790528093350742301796902566498448356549789490042157679639354073467874553062921092583507993232059459725131100594695292089018124987001538508261926243519055260946123530853473548791002678064221136515482275090203334849266182165176734834495815936 (-2042277726757666729/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_1 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3545991157965308679960012714405737845359239167206361430369993227548964049793655549928225448463603888628367328819843471622745115133378842081548454022883232332835396451031097998865701064813217379996084893183949204588692025510939247142936014005436672 (-510519532720287633/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_2 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3547476380039438257941553601839527650495118790968234410821657629539108524902999552303236282467429928949389376322604829264981295733194621664571679219352031728139434356360950789683070353918111514499566876250564440321656879337819366895328266413113601 (-255366684549266633/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_3 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3545094857009645668168988391414354409551446483196653016378380846614403428921969337818043499475874428707601191287692971365258320455697300648870866397991065385841719626905948916687993694291197836186362212003319626218908887816911018139312742885196033 (-127597622238276027/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_4 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3540983557267009997120332855974802546999443593286480421741267586340229636932722297260691529021197224542681572432701877191796731222200308379368479344643158247275390228489751235330117663470362867450176763384497913194918507481937117100831228064968834 (-254899291918510879/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_5 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3547499327385982826032131222431235053741114025650687994659013855057744782995004946730748133599852011874862076853057656609722242224707922864009528483990659004790639175111802755518251581571181699870265837585590690115210163358948074626049725151019265 (-1021473310312204377/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_6 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3545547005691443800309500819346199318440758302752928687293088395502238294627281167356708572063464391282879121144641742460613155125465793008676256118033128327408154684292646220833068502082219325232420357120319919354215291617761041030679688101724417 (-510455583017037/125000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_7 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3545829172099066036184624116149449171942850825210807278373243638322380565145977661990926196307915825799870833848792388850779377598538653635642664558802116874536246574941153102348481654240442047505128343901550428021293207230250651672589881649103105 (-2041984827268526953/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_8 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3541998840605210307676886120528756742193305706514746491629483955288615463788333301017812229882013437754892668664085978480853385711803763615842421789825768407547614381283923568580197011473280896504901879873478302893217855778585934884944709378461826 (-254972372164264251/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_9 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3547514174136868755332163835878538676935219838733938744981052566140096527697421902326783342583045875186391299352524752172535746474656359145221115349576216874722813715393903207917577381460911120985908491965387193666884528420721373048491807707345024 (-2042955171516380281/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_10 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3546171611105898822921322059674770514128732102597463133613370752449945910033900873324234179664457478122920112185875588132466365009346327589141223699106748809183013917971950848496189005900880775619330417791435268637396045075253893324598255500361984 (-127636376549743837/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_11 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3546597530527798591714753966326619284238421155289270328426472656473977668010208835085476599728666622872068311079129280392850019131854290903780388083974814374990126005242248179939915602572371384090198849931070491919013337721306747900937388186370304 (-1021213642134567751/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_12 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3546825597458948367527600954391220980351529989688341669529392865664275204729717055709846951044619627566927342752927413428763615496783937982590959906741858916750031071105786680504286045750496831666146930916091536248701568376395879746053814817620224 (-51063965948553711/12500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_13 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3547286055111856432775945392395381963624886398695024144598882554511159227108092042821939109804708041999112215305692749963058944340161157336739696336675091430838089821062948972755737449015870440033084225612331135003961624678209471266016647621853312 (-5107059604729131/1250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_14 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3546154315943463270633408793509891685764499686611104945107478700826344052544323932344938576263355792832004089976855715329112382022961666102353225606582554766013873698919894387773101232495411566919723273646141113393791910003332569633208220453667082 (-2042172064361227321/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_15 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3547013421881118009169331917887131797793466958187196578882078221278779820028594959544772098561063134977415496386987392518107764506501168445057320132400442912636176380578922414992344973084766738590569795729543175212431432952109262313353957240701185 (-1021333428363828459/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_16 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3542457266597470615743006503595922614236417515328500501948721267305924154704264104629566683777679687623899565928120641332820461395991554560777091643559699983366196982141712701368596477977263447160035494199911814372877605548240112652321476076376194 (-2040043016593961581/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_17 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3547147172873746738822456208787047983100309770599342229065717467387538126996693736613688456871373821185861470395744393919977179511730046061733404661211887743924508106025373051249372707358329106164679445729378568621652588191738946788313103484551424 (-510685965507661913/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560012_18 : ReplayLeaf 122 11 := (decodeReplayLeaf 16 3547420691700151257527504418699907878939067267355220007696031749961378004387583206101990838283309473920164747185612146733449711691355008300394706397719962056298075728635053121643800606533538486252423903404208044006915277065465253344723918025351296 (-255362670581229619/62500000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560012 : ChartTree 122 11 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560012_0)
            (.leaf leaf_relativeHlawka320Band1BoxCap560012_1))
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560012_2)
                (.leaf leaf_relativeHlawka320Band1BoxCap560012_3))
              (.leaf leaf_relativeHlawka320Band1BoxCap560012_4))
            (.split 0 true
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560012_5)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560012_6))
                (.leaf leaf_relativeHlawka320Band1BoxCap560012_7))
              (.leaf leaf_relativeHlawka320Band1BoxCap560012_8))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560012_9))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560012_10)
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560012_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560012_12)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560012_13)))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560012_14)
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560012_15)
            (.leaf leaf_relativeHlawka320Band1BoxCap560012_16))
          (.leaf leaf_relativeHlawka320Band1BoxCap560012_17))
        (.leaf leaf_relativeHlawka320Band1BoxCap560012_18)))

private def supportIndex_relativeHlawka320Band1BoxCap560012 {n : ℕ} (start : ℕ) (h : start+n≤122)
    (j : Fin n) : Fin 122 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560012_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560012.support (supportIndex_relativeHlawka320Band1BoxCap560012 0 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560012_through122 : ∀ j : Fin 58, ((model_relativeHlawka320Band1BoxCap560012.support (supportIndex_relativeHlawka320Band1BoxCap560012 64 (by decide) j)).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560012 : ∀ j, ((model_relativeHlawka320Band1BoxCap560012.support j).witness).Valid supportGridRelative521d160n64 (521/361:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560012 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560012_through64 a
    rwa [hEq] at hValid
  by_cases ht122 : j.val<122
  · let a : Fin 58 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560012 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560012_through122 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560012_0_valid : leaf_relativeHlawka320Band1BoxCap560012_0.Valid model_relativeHlawka320Band1BoxCap560012 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560012_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_1_valid : leaf_relativeHlawka320Band1BoxCap560012_1.Valid model_relativeHlawka320Band1BoxCap560012 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560012_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_2_valid : leaf_relativeHlawka320Band1BoxCap560012_2.Valid model_relativeHlawka320Band1BoxCap560012 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560012_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_3_valid : leaf_relativeHlawka320Band1BoxCap560012_3.Valid model_relativeHlawka320Band1BoxCap560012 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560012_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_4_valid : leaf_relativeHlawka320Band1BoxCap560012_4.Valid model_relativeHlawka320Band1BoxCap560012 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560012_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_5_valid : leaf_relativeHlawka320Band1BoxCap560012_5.Valid model_relativeHlawka320Band1BoxCap560012 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560012_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_6_valid : leaf_relativeHlawka320Band1BoxCap560012_6.Valid model_relativeHlawka320Band1BoxCap560012 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560012_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_7_valid : leaf_relativeHlawka320Band1BoxCap560012_7.Valid model_relativeHlawka320Band1BoxCap560012 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560012_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_8_valid : leaf_relativeHlawka320Band1BoxCap560012_8.Valid model_relativeHlawka320Band1BoxCap560012 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560012_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_9_valid : leaf_relativeHlawka320Band1BoxCap560012_9.Valid model_relativeHlawka320Band1BoxCap560012 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560012_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_10_valid : leaf_relativeHlawka320Band1BoxCap560012_10.Valid model_relativeHlawka320Band1BoxCap560012 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560012_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_11_valid : leaf_relativeHlawka320Band1BoxCap560012_11.Valid model_relativeHlawka320Band1BoxCap560012 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560012_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_12_valid : leaf_relativeHlawka320Band1BoxCap560012_12.Valid model_relativeHlawka320Band1BoxCap560012 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560012_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_13_valid : leaf_relativeHlawka320Band1BoxCap560012_13.Valid model_relativeHlawka320Band1BoxCap560012 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560012_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_14_valid : leaf_relativeHlawka320Band1BoxCap560012_14.Valid model_relativeHlawka320Band1BoxCap560012 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560012_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_15_valid : leaf_relativeHlawka320Band1BoxCap560012_15.Valid model_relativeHlawka320Band1BoxCap560012 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560012_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_16_valid : leaf_relativeHlawka320Band1BoxCap560012_16.Valid model_relativeHlawka320Band1BoxCap560012 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560012_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_17_valid : leaf_relativeHlawka320Band1BoxCap560012_17.Valid model_relativeHlawka320Band1BoxCap560012 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560012_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560012_18_valid : leaf_relativeHlawka320Band1BoxCap560012_18.Valid model_relativeHlawka320Band1BoxCap560012 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560012) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560012_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560012 : tree_relativeHlawka320Band1BoxCap560012.Valid model_relativeHlawka320Band1BoxCap560012 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560012_0_valid,leaf_relativeHlawka320Band1BoxCap560012_1_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560012_2_valid,leaf_relativeHlawka320Band1BoxCap560012_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560012_4_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560012_5_valid,leaf_relativeHlawka320Band1BoxCap560012_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560012_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560012_8_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560012_9_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560012_10_valid,⟨leaf_relativeHlawka320Band1BoxCap560012_11_valid,leaf_relativeHlawka320Band1BoxCap560012_12_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560012_13_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560012_14_valid,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560012_15_valid,leaf_relativeHlawka320Band1BoxCap560012_16_valid⟩,leaf_relativeHlawka320Band1BoxCap560012_17_valid⟩,leaf_relativeHlawka320Band1BoxCap560012_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560012 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(521/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560012.orders model_relativeHlawka320Band1BoxCap560012.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560012,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560012.orders model_relativeHlawka320Band1BoxCap560012.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560012.orders model_relativeHlawka320Band1BoxCap560012.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560012.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560010_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560012_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560012_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560010_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560012_10_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560012.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560012.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560012,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560012.signs i (model_relativeHlawka320Band1BoxCap560012.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560012 p (13/4 : ℝ) (521/160:ℚ) (521/361:ℚ) supportGridRelative521d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative521d160n64,support_relativeHlawka320Band1BoxCap560012,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560012 valid_relativeHlawka320Band1BoxCap560012
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(521/160 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560010 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560011 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560012 p ha hb X h he ht

#print axioms solution
