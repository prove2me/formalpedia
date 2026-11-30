-- Prove2me | solution 1 for Hlawka320.b0r56p87
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:25:36.131711+00:00
-- url     : https://prove2.me/submissions/8a4aff78-1506-42ea-9677-c30ec676e2a1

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

def gridExponentsRelative259d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226869535864, 10226869535867), (10455304405843, 10455304405846), (10685291447079, 10685291447082),
  (10916817802889, 10916817802892), (11149870911233, 11149870911236), (11384438493768, 11384438493771), (11620508545471, 11620508545474),
  (11858069324778, 11858069324781), (12097109344208, 12097109344211), (12337617361452, 12337617361455), (12579582370886, 12579582370889),
  (12822993595489, 12822993595492), (13067840479139, 13067840479142), (13314112679269, 13314112679272), (13561800059854, 13561800059857),
  (13810892684715, 13810892684718), (14061380811126, 14061380811129), (14313254883698, 14313254883701), (14566505528527, 14566505528530),
  (14821123547600, 14821123547603), (15077099913431, 15077099913434), (15334425763925, 15334425763928), (15593092397458, 15593092397461),
  (15853091268152, 15853091268155), (16114413981345, 16114413981348), (16377052289244, 16377052289247), (16640998086745, 16640998086748),
  (16906243407423, 16906243407426), (17172780419669, 17172780419672), (17440601422985, 17440601422988), (17709698844411, 17709698844414),
  (17980065235089, 17980065235092), (18251693266958, 18251693266961), (18524575729561, 18524575729564), (18798705526981, 18798705526984),
  (19074075674873, 19074075674876), (19350679297617, 19350679297620), (19628509625556, 19628509625559), (19907559992341, 19907559992344),
  (20187823832365, 20187823832368), (20469294678284, 20469294678287), (20751966158620, 20751966158623), (21035831995452, 21035831995455),
  (21320886002175, 21320886002178), (21607122081336, 21607122081339), (21894534222547, 21894534222550), (22183116500451, 22183116500454),
  (22472863072772, 22472863072775), (22763768178409, 22763768178412), (23055826135605, 23055826135608), (23349031340161, 23349031340164),
  (23643378263714, 23643378263717), (23938861452063, 23938861452066), (24235475523547, 24235475523550), (24533215167476, 24533215167479),
  (24832075142602, 24832075142605), (25132050275639, 25132050275642), (25433135459827, 25433135459830), (25735325653538, 25735325653541),
  (26038615878921, 26038615878924), (26343001220584, 26343001220587), (26648476824321, 26648476824324), (26955037895865, 26955037895868),
  (27262679699683, 27262679699686)
]

def supportGridRelative259d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative259d80n64[i.val]!⟩

theorem supportGridValidRelative259d80n64 : supportGridRelative259d80n64.Valid (259/179:ℚ) (259/179:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (129/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2397743141239/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1660937809217/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12397743141239/10000000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12397743141239/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(129/40:ℚ)) ⟨12397743141239, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1757335118807/1250000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1757335118807/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(129/40:ℚ)) ⟨1757335118807, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (129/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2519243/2150000:ℚ),(6154277/2687500:ℚ),(709413/1000000:ℚ),(2397743141239/10000000000000:ℚ),(1660937809217/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560870_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560870_0_valid : cap_relativeHlawka320Band0BoxCap560870_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560870_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560870_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(630731/25000000:ℚ),(9471/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560870_1_valid : cap_relativeHlawka320Band0BoxCap560870_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560870_1) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560870_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560870_2_valid : cap_relativeHlawka320Band0BoxCap560870_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560870_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560870_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(9471/3125000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560870_3_valid : cap_relativeHlawka320Band0BoxCap560870_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560870_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560870_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(630731/25000000:ℚ),(1411941/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560870_4_valid : cap_relativeHlawka320Band0BoxCap560870_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560870_4) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560870_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2486139936457/2500000000000:ℚ),(252081/10000000:ℚ),(252081/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560870_5_valid : cap_relativeHlawka320Band0BoxCap560870_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560870_5) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560870_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560870_6_valid : cap_relativeHlawka320Band0BoxCap560870_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560870_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560870_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(1411941/100000000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560870_7_valid : cap_relativeHlawka320Band0BoxCap560870_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560870_7) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560870 : ChartReplay 64 137 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative259d80n64 (by decide) (259/179:ℚ) 3231602064261283115890949716928903807539708554471245759649710156671551003238773166310663473637230479783899670320756743542348145647779380114235986373856621230101016138660437449164297641809087905543300058428304597483083529431234029709582247930592199299571459950695697000911277352278035669062852552346296075787677399858985743527843771027332528863542706647218979508186303793506861290867102105287276088666597141444088774467843164159572741128768539983137256311939076176606780588703309810092091914218697355802594098547733515780067688840699929161390273511682579484554828323090605616814826213911153256241385163591198804537497696340486552234919602436808020136956866853625622324630634816485070192438855018212054009485275330756999700442560922448675595364064979892607141351564113409028099359099760590935641853728654457458427546356661386869018340210459790211264076900139497122405204962674366297552726108257857886188135889847208713819228007291147758125091648867553354776989258909672216267604993303708900246316921025030305736021765851427372812448393648663118260086776671633884008072834039297278139040286842432952057158563085177442922977060907040479689009690890040800171050824845640161565756201980527295181926198479542021834493935362611848205420682704384235744652075911258189125455616119442914907405589794371252387267987910819189956207089000035957597930715913106680046326910590454039871782231182896317471747709105016818345340596012048855715464125920839473552281125166519700436183375460065978081656380555726432046007010181525881048595613953104993192165777142261195812311153571306899014936705352006067146604422487648483900436688925131978574058727077597054223901245740125396931876395407060008037511883786973857765809236222338466444189154018109039770660838893058002639020327127716987501880635974593811234561435051976951312369745986168561008350103076931484828923189622283928766363743369338141293031883804363429981540254274878988285170916654633411131990938686084166902783914743873416778881875142054474167806748960778898277749000249558297966970288377714851482891431938292006569280160056198219024514711093128015111484467229375715957744232712323714377583882768337074193970177372807087393019729311224559450006893153155629852392722088393176421153698952386688724566305497774225684596233298984676984043617441678030553260038952472384394667616876723785057195478852363315905699960392565866201046670031784927328473201589667063185545975203551405419899915134162758658964024239160781975058272925878098710314258679344394787660120201181074455050829963408037012646505846554401078760227696034046993831569747059838321197601508677070704931450129497273148643248785100484812776604973332890345653226657000441325470502989149719986780323285721668056140521146562273693910518513834572401641210057358477194377574672429477817051716477049732942031043027843697035428190619910376417405741922429331413182600023466190583464140237845885395673464816942933951813759388686887927101159601156564741074399100397905640554804247980127716466861470654452051502817377020270855304861113587149997682783188738536694505116030614926165580410905701941723078636498629102558130214825318182613983146271110118162493830179830408773074150470381378750014478021209949512397424738358641658895319231081836661243756301898900459926243571603161149462882169644825867685669861052932693545782304128085876699318913322684344404083082786463047034824913410245254656668595666712699413084245641927552725053633009559382809869869617690749106190488368849057656109471620720324171495676818453607123642295627456175546789006840394015098414158614175444 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560870_0,cap_relativeHlawka320Band0BoxCap560870_1,cap_relativeHlawka320Band0BoxCap560870_2,cap_relativeHlawka320Band0BoxCap560870_3,cap_relativeHlawka320Band0BoxCap560870_4,cap_relativeHlawka320Band0BoxCap560870_5,cap_relativeHlawka320Band0BoxCap560870_6,cap_relativeHlawka320Band0BoxCap560870_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560870_0 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3499179274281873920504350637980645142354957330811529384270349223208014144991860876355826184293949398636839881921779521296297222454430466185194013100949479570897070550109620509821536085707206928981359457127650500155207196976825658915466239852990720 (-1733003106715159281/430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_1 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498943757928349943081813820781024377307719199982030507068265362158958814415394633997959259338662818322348224535106355866688874433182011768014884288877536055584944604148070039904389429115507629532018284073342256276725380309737919183824058786910336 (-86644326601522188688323/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_2 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498633643163358717919989804711101487159973321437194036736483136122394782764104685286803437208065280973419708289773851367879408005397370078390197000078688161621053783720037058667081831647940327929691780832895726005525672450411330190546603305390336 (-43318323201625052690163/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_3 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498584727026229606437380254647971955478878869882495707521462039421132589393640942416554299582932438965648858259808947705146128070071691203120362315581690704898877440584641636816471709478687133284800013549161875707810580310649436377528424971161857 (-1082942931985476443217/268750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_4 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498200612929191728794852512623580256411050517490313224982596342215967255959753206529970264021631327226357804635872687146461024126838888373436519359666883801172656551184500037232437038689691216520372343163371324115679179044827634098269826718871683 (-86625921840272026045683/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_5 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3497757658814170668379258922347692331205610473957996863519960151120487671877150252338104345357263933834745848142175738794761516608212888060358081819730224588372052246057042703056301050780484805398641054203349833303185663198399622830606157350736003 (-86614954990430258142003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_6 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498085198976253953432793151246975462685020765073737659935642380630811594701404759960945972919919135526749779439239026908035323986877241346417017872994744793891265585004892485569827327847786893547679223743298606130778168477496006603886778002976899 (-21655765753766026003371/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_7 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498084704084557763092191033110129073301514433019935484708197972867550334071414968932488535371698506643624532295072447346245566531246736390163759188816956414759317160172040627068539350375891768098957396735054638539720438424463814426259058401812608 (-86623051644262774542003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_8 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3497633258669907253570335751935180800390942114451252800960785775098908314057868566176137349224325601383253784517452782464244288067781553592155934087025702659219767107825710329793734815458931430512668991090260515710612128433576151363913637738713219 (-216529681598598873/53750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_9 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3497724501070525479596336977686113704215264440526613197767644829574085180694107551335746417073744801192266931501817164974179071015469205396951186493526668470348206134485151198379944600546850564791467423341106901148404017346342718629695597707411587 (-21653533142259576827451/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_10 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498940007170231778010454203786991507527806378676655824947619763890313403628319997797141059791346332427156832247247164357762890796240470613001624979349576976138830508173906047007954159068028378035814048025611034304891178454811287970826086289510530 (-86644231758966874842003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_11 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3499020856845230003103130662139403049078411461570134501964890985384756160027664130950006149558793631782647144474933775082417697331912056014200757364502945553190598045409665676641763672143704749218411955162790252961272728592646393035815963919175941 (-86646232821287891628519/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_12 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498546047333133041292520307803603449420610971100412525574796079363748960025697044053210414455228846151127277405626423136728047402753309119649354779986075155318413447887665060015824704739936583982197507801951701631572641656680527826392703545372802 (-541465478338419175023/134375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_13 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498696546502637487579197456894375057958907639498558830181026640721565523490189816794694992181925129632811666731970020821287502308309970059089730237509727938513497989455388176895947675885593552872550588473819249228730787918595131598362257728524549 (-86638202266716390857997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_14 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3497901776485486980187503033448086978458048216318113415438932502798938097974109585324672667592057241256428244108819401629492522602397182344459590169061175928558849758076263743781655665784370052096879855776307506764712782777374693511948932626239617 (-86618522331578664088323/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_15 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498514686827752862929970683953494793000091870731887537884350936937737778965728311373257584631409829413346706376320616562212100739509618532981786721110646376848200701762235268094310900600595187561382707384821302402578852894583408605054626382008581 (-541460624740061545023/134375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_16 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498135261178363207213864335764581153756656746542172681122923081662088688796061372723736512648553969054804806527971767029460974815050122459115803090122153396340632599513808860477864712754376851682763701261680181872919352137206822394498966338687105 (-86624305200070171992003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_17 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3497671026720405324317875174006212452977046014475775671541168793584667426706762771238223971300895527507676197899341085560051858346294363820525132331863176176667320234862352154803873697908576993567284614846373259527679760795956560334020365560311937 (-433064041378919469/107500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_18 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498662789679570760588080334105208705497795323528805659446700013548397082716118951215643404827150521530882477520204121294233907540400721502357322343029612384953465111180710256586060784629006633180223623095502583701091167143516095197625536528830725 (-86637367935870714671481/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_19 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3498427950546263164865969717460167520729346421226563055150846001684653221830280477875527859462948267426739707525980864653514842232867080351666350955900577353473413851577461622624809813728035209742099496847808690168877263405821377735723482453692677 (-10828943855498915733669/2687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560870_20 : ReplayLeaf 137 8 := (decodeReplayLeaf 16 3494980925694572330505657642248008521412370919704812506408032695942114942682034785876877528371570428169620882110904058762648622930743542123866049326184051758399982190201796514825078200911147377298210652537562025488561354743859418047115486626631942 (-21636548261463772603371/5375000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560870 : ChartTree 137 8 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560870_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560870_1))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560870_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560870_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_4)
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_5)))
        (.split 2 false
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_6)
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_7))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_8)
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_9))))
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560870_10)
              (.leaf leaf_relativeHlawka320Band0BoxCap560870_11))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560870_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap560870_13)))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_14)
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_15)))
        (.split 0 false
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_16)
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_17))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_18)
            (.leaf leaf_relativeHlawka320Band0BoxCap560870_19)))))
    (.leaf leaf_relativeHlawka320Band0BoxCap560870_20)

private def supportIndex_relativeHlawka320Band0BoxCap560870 {n : ℕ} (start : ℕ) (h : start+n≤137)
    (j : Fin n) : Fin 137 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560870_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560870.support (supportIndex_relativeHlawka320Band0BoxCap560870 0 (by decide) j)).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560870_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560870.support (supportIndex_relativeHlawka320Band0BoxCap560870 64 (by decide) j)).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560870_through137 : ∀ j : Fin 9, ((model_relativeHlawka320Band0BoxCap560870.support (supportIndex_relativeHlawka320Band0BoxCap560870 128 (by decide) j)).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560870 : ∀ j, ((model_relativeHlawka320Band0BoxCap560870.support j).witness).Valid supportGridRelative259d80n64 (259/179:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560870 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560870_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560870 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560870_through128 a
    rwa [hEq] at hValid
  by_cases ht137 : j.val<137
  · let a : Fin 9 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560870 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560870_through137 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560870_0_valid : leaf_relativeHlawka320Band0BoxCap560870_0.Valid model_relativeHlawka320Band0BoxCap560870 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560870_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_1_valid : leaf_relativeHlawka320Band0BoxCap560870_1.Valid model_relativeHlawka320Band0BoxCap560870 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560870_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_2_valid : leaf_relativeHlawka320Band0BoxCap560870_2.Valid model_relativeHlawka320Band0BoxCap560870 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560870_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_3_valid : leaf_relativeHlawka320Band0BoxCap560870_3.Valid model_relativeHlawka320Band0BoxCap560870 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560870_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_4_valid : leaf_relativeHlawka320Band0BoxCap560870_4.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560870_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_5_valid : leaf_relativeHlawka320Band0BoxCap560870_5.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560870_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_6_valid : leaf_relativeHlawka320Band0BoxCap560870_6.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560870_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_7_valid : leaf_relativeHlawka320Band0BoxCap560870_7.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560870_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_8_valid : leaf_relativeHlawka320Band0BoxCap560870_8.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560870_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_9_valid : leaf_relativeHlawka320Band0BoxCap560870_9.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560870_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_10_valid : leaf_relativeHlawka320Band0BoxCap560870_10.Valid model_relativeHlawka320Band0BoxCap560870 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560870_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_11_valid : leaf_relativeHlawka320Band0BoxCap560870_11.Valid model_relativeHlawka320Band0BoxCap560870 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560870_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_12_valid : leaf_relativeHlawka320Band0BoxCap560870_12.Valid model_relativeHlawka320Band0BoxCap560870 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560870_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_13_valid : leaf_relativeHlawka320Band0BoxCap560870_13.Valid model_relativeHlawka320Band0BoxCap560870 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560870_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_14_valid : leaf_relativeHlawka320Band0BoxCap560870_14.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560870_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_15_valid : leaf_relativeHlawka320Band0BoxCap560870_15.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560870_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_16_valid : leaf_relativeHlawka320Band0BoxCap560870_16.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560870_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_17_valid : leaf_relativeHlawka320Band0BoxCap560870_17.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560870_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_18_valid : leaf_relativeHlawka320Band0BoxCap560870_18.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560870_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_19_valid : leaf_relativeHlawka320Band0BoxCap560870_19.Valid model_relativeHlawka320Band0BoxCap560870 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560870_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560870_20_valid : leaf_relativeHlawka320Band0BoxCap560870_20.Valid model_relativeHlawka320Band0BoxCap560870 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560870) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560870_20 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560870 : tree_relativeHlawka320Band0BoxCap560870.Valid model_relativeHlawka320Band0BoxCap560870 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560870_0_valid,leaf_relativeHlawka320Band0BoxCap560870_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560870_2_valid,leaf_relativeHlawka320Band0BoxCap560870_3_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560870_4_valid,leaf_relativeHlawka320Band0BoxCap560870_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560870_6_valid,leaf_relativeHlawka320Band0BoxCap560870_7_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560870_8_valid,leaf_relativeHlawka320Band0BoxCap560870_9_valid⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560870_10_valid,leaf_relativeHlawka320Band0BoxCap560870_11_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560870_12_valid,leaf_relativeHlawka320Band0BoxCap560870_13_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560870_14_valid,leaf_relativeHlawka320Band0BoxCap560870_15_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560870_16_valid,leaf_relativeHlawka320Band0BoxCap560870_17_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560870_18_valid,leaf_relativeHlawka320Band0BoxCap560870_19_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560870_20_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560870 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(259/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560870.orders model_relativeHlawka320Band0BoxCap560870.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560870,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560870.orders model_relativeHlawka320Band0BoxCap560870.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560870.orders model_relativeHlawka320Band0BoxCap560870.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560870.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560870_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560870_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560870_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560870_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560870_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560870_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560870_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560870_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560870.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560870.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560870,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560870.signs i (model_relativeHlawka320Band0BoxCap560870.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560870 p (129/40 : ℝ) (259/80:ℚ) (259/179:ℚ) supportGridRelative259d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative259d80n64,support_relativeHlawka320Band0BoxCap560870,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560870 valid_relativeHlawka320Band0BoxCap560870
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(259/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560870 p ha hb X h he ht

#print axioms solution
