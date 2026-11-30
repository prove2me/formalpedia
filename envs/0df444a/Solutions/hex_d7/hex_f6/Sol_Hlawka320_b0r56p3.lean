-- Prove2me | solution 1 for Hlawka320.b0r56p3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T10:58:24.774225+00:00
-- url     : https://prove2.me/submissions/f4287739-d266-450f-99e7-47caea0133ee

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

def gridExponentsRelative513d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227873331420, 10227873331423), (10457341270365, 10457341270368), (10688390560660, 10688390560663),
  (10921008253234, 10921008253237), (11155181694578, 11155181694581), (11390898515796, 11390898515799), (11628146622218, 11628146622221),
  (11866914183528, 11866914183531), (12107189624383, 12107189624386), (12348961615491, 12348961615494), (12592219065114, 12592219065117),
  (12836951110977, 12836951110980), (13083147112552, 13083147112555), (13330796643705, 13330796643708), (13579889485673, 13579889485676),
  (13830415620358, 13830415620361), (14082365223923, 14082365223926), (14335728660662, 14335728660665), (14590496477143, 14590496477146),
  (14846659396601, 14846659396604), (15104208313561, 15104208313564), (15363134288699, 15363134288702), (15623428543902, 15623428543905),
  (15885082457539, 15885082457542), (16148087559919, 16148087559922), (16412435528933, 16412435528936), (16678118185868, 16678118185871),
  (16945127491380, 16945127491383), (17213455541628, 17213455541631), (17483094564554, 17483094564557), (17754036916305, 17754036916308),
  (18026275077785, 18026275077788), (18299801651339, 18299801651342), (18574609357556, 18574609357559), (18850691032190, 18850691032193),
  (19128039623188, 19128039623191), (19406648187829, 19406648187832), (19686509889959, 19686509889962), (19967617997325, 19967617997328),
  (20249965878999, 20249965879002), (20533547002891, 20533547002894), (20818354933349, 20818354933352), (21104383328835, 21104383328838),
  (21391625939677, 21391625939680), (21680076605905, 21680076605908), (21969729255145, 21969729255148), (22260577900588, 22260577900591),
  (22552616639025, 22552616639028), (22845839648938, 22845839648941), (23140241188658, 23140241188661), (23435815594578, 23435815594581),
  (23732557279417, 23732557279420), (24030460730547, 24030460730550), (24329520508359, 24329520508362), (24629731244685, 24629731244688),
  (24931087641271, 24931087641274), (25233584468283, 25233584468286), (25537216562871, 25537216562874), (25841978827761, 25841978827764),
  (26147866229902, 26147866229905), (26454873799140, 26454873799143), (26762996626934, 26762996626937), (27072229865111, 27072229865114),
  (27382568724651, 27382568724654)
]

def supportGridRelative513d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative513d160n64[i.val]!⟩

theorem supportGridValidRelative513d160n64 : supportGridRelative513d160n64.Valid (513/353:ℚ) (513/353:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560030_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560030_0_valid : cap_relativeHlawka320Band0BoxCap560030_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560030_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560030_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560030_1_valid : cap_relativeHlawka320Band0BoxCap560030_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560030_1) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560030_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560030_2_valid : cap_relativeHlawka320Band0BoxCap560030_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560030_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560030_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(147291/10000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560030_3_valid : cap_relativeHlawka320Band0BoxCap560030_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560030_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560030_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(160859/50000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560030_4_valid : cap_relativeHlawka320Band0BoxCap560030_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560030_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560030_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(621402749413/625000000000:ℚ),(2624101/100000000:ℚ),(2624101/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560030_5_valid : cap_relativeHlawka320Band0BoxCap560030_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560030_5) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560030_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560030_6_valid : cap_relativeHlawka320Band0BoxCap560030_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560030_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560030_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(147291/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560030_7_valid : cap_relativeHlawka320Band0BoxCap560030_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560030_7) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560030 : ChartReplay 64 172 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative513d160n64 (by decide) (513/353:ℚ) 4096565014651294999269989932725049227817887031186572075621520132279745967806070755848343469904543918258825183194498268265684113638061155430413711109250357315109356932881063755854339322388219263380249322506650491188555228458847700899773237227021742622099638330555719951436618639869487814770027463164779470839311037837350409056110421875950954386558624563951513711644606335656950577026772731637255124004452720911644243278475421316286254804416063450229980722890779812158497029562187243702059719261958904922034460973908221350929641032138009105449155316550143263678414076511753304727896438291316922367590519673193345982366709570548451645411276853648719904638628896454902884676710916779567569690014232626638631429913043632727937175447599926925516048954348350652803853960568669442455769928895616108751510087262454208315823650395351351276045726572954649676566194774610904586525029204733021427229894483902363544637078813471550559184714823022842574363948651938230430904790389128380676394118831870791566553529925602691799882098626555945483306500845330935792709168395441402958025948344896875617305689895521305101876813645487402576192786591970486910627324645478215430523539425995050158655849779222904320559468176781064348062820477471678464079603692407731952006137648761212480463041160913158975783655076231621966801234358579555593063315345042440180147378158478276129114324758102442034931966735149544791329730441406305614208874934780101206108059969777466066022821990137710432359909436840729189080100235584028477293242977047061328190095011914577396062125307044057573087334261686994908596616026187905310371977675279135343998640948923737272679547852364930987265612334101515664178561248971650825329792684707528997031938245000590730220959353152231152582185672845129961912130221669011959108025391670701030686287558708678327326686370756727350952618876483097464042948150979403037913778101504560239517033247856456524752120233345097659167310747258360228496881086467807811993078187073815941814621521244114571175221723406950592130796015620301613736954844795943978026069967496979615012180754016001024610474649408000167409116789288633325091247814934928539720799931730718736689642144643362209040923248144135516471729964922666800994239154686544783984985793717379235802804354659542077628737461409874287625060111991185256392811608882249821033226567389498317759114748002176775068022310955362313521002513719676926087969438971428548885490414265026324335250083504014384929645845908319500754864776401047919260550621480082254328350273884942890006406711001882104094453163766250680139657144797208849955516532292899966001885677664690092243604604621057918076811502160718864309477675996801761691373664575752338206324538807087510026379677049122087874418426582765109573937017355384767230992712566164729123576795923280168996274950529609388145941738953351079984533730765027451638614328897561810040008352171356586753705280498901638795116183427321833456297156085241413712350818554166227334464859646531014204456369684062983181372378570789851982003839002704577936652403945228102969001586532913129122812830763911309715578530231655221568456423366708841471545137296286086905119331023694152569551682271310206830091746658346440313914914216790757713824931954523319446787548087872515583489828175231929097786020440853403819794840361561962613243200486950778952893344426885937179114282479165859916068926616534874227824030972726975558103664788360248795081040343278035346421652284120626662831463925933030395766103131627312469922506301186022056191246817880836409053936519983328744135671473312565935717119169237548474579784528243519678044620823173735993664570337998819966305462471694698741685215894921804453760169871773088446136543742347673197210295163016584664873007042949130214805414688467097861710330262401046249312520712003018590233023731335833150655489842596956725961776632395464434033008784466541785645021248135276093906674295624935491642256455610118464751132331748680046755846085049254596999123496616166324496038047647579356820027422403075798620394065607175035294920648410510672607338704186481512675826936534450839818595817212007962995605982041796110056009516691897493087245797999494957916749083555156600642049568933489294935862061204165805603859265928852895232487570386628995683531964732834452595897498120318029000355782657228931455241347284772225421751898158638918670054871830301978975790107041548703281750164538735517086946173596246953606787839521386577149941423677653863299744814497841845903517627480870715795 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560030_0,cap_relativeHlawka320Band0BoxCap560030_1,cap_relativeHlawka320Band0BoxCap560030_2,cap_relativeHlawka320Band0BoxCap560030_3,cap_relativeHlawka320Band0BoxCap560030_4,cap_relativeHlawka320Band0BoxCap560030_5,cap_relativeHlawka320Band0BoxCap560030_6,cap_relativeHlawka320Band0BoxCap560030_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560030_0 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3453101497312408726096608872419237281110588106346793961069169729969773332309566087471472269724905695957951623224031546277998044886935640414158253495307504199103913430490130391137950379534295646621348869472293315942823239415504747287880819177435265 (-497146125961381089/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_1 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3453032472944256319238797832296599752341920580494254202552805028866775687611762615744665845877491419255265755450997726408847868719703560040516777372961549997769656790709054672733367445108926377782741090036063932786691962046150365745509128336916609 (-49713617395433277/12500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_2 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452371479966665251873746308282488200556819365255810439810962607565766160917428174250852387697093900969515285097390228368181924687559682893325563775187392202514012467843886315982105975011332312949901925397177019042915035164412621301660953483084032 (-198816404635581363/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_3 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452287270237518969251601581861848590499786533223033355914871709460995827998950919577409862241614906141485389811790050500459256356467918832191736185389987776870300907015196620661472590385490213906512498367736968928484836296129530564746636356006017 (-19881155867325213/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_4 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3453643586048257019666973174972161252395156569488622224867582228966719432455952576712852159285286091111546564998464534565299470188874454504401839069431801158522306230873540568211505785173698699399517129181689711455189577655284968261815356206285057 (-198889670917297773/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_5 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452716080868802262442948550660465331334351962163295750233797158769565482794666631064400723427963011921639204337098558210617539050032314394410761220306214713457401685228023568958917572188768888751627754452268110580994095586701638873529277808836865 (-124272655938719823/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_6 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3453885405759174582595855128018811501647743248310568376149006724922915206712474665476077241256812775651164184568605853381569216730556008683404338435505789096592570297570082550650165723053035318050385167137807924574688380440122457354871088318447873 (-124314743093627661/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_7 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452979519532763810524610264949492994785345106789378832941254025849094698523042155062049792671164069185125563875060819898425982643132022804278921760502767405249187425111718964050442812385314848374084453917392793233189553260583338640744910762475777 (-497128553584728801/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_8 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3449467377352626521371211573858954452560468743443578496387607774781119860075108569413728560100010066437956175167287841727009840143171482706753177589016014855202587339644401237566268992280497084838023889506382573715381297144169142100249575238074626 (-993245836952569419/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_9 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452201784208734997727668519948812888364611324538578332198620311294547446829451672568226468872888273410761753705653311294004347357266112555910532827548846243296249727989847576103850554057907076968814190203483120667496083575977613423336458691375233 (-198806633655075987/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_10 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3451994346447237356776462028454348756725766286752923342102768616557001324079044503889564305060535573691313872772863336370488181785404451675695743049877033499100656878967045046818218517317919129425486707560720327714312884563481861742125556152356994 (-248493358895131251/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_11 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452076185905628289873092393598047748064932439725412043503792011305379043275976581906323843214315509785804161149388273572154626345536847332906652314333697984969412353530915497010027764298553867131249950145563997512257357914224435550984271589396609 (-39759880837195869/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_12 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3451900733775862877757097893414727174164482549174625146075482742279272009617836332720235230657846268919957103829601466232973442048397523978323963419915970987580834417216495100627727504865838123087848443768583689170385971726425754222535614855131265 (-496973245261767117/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_13 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452545864172244109279783966854124600601482776285678157591767589610708358949001955879790226643751977150999064253420155979752852815685379555433707004985206881777771131570374402657573452467031604961810879297952666182870943768218216638686366152634498 (-994132236940521849/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_14 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452251117096765602925448877325839483773529080217969935637311726148137104713731383270185659873427557825517724952245627499834289478393659198402416144473710126570172921111222082438889876412424813520867911847181986085002038494289360924870831586427010 (-994047374040464667/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_15 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452684381753314772978202620205428919873029707961046717331578724416957837063455148235208315039423983043115831573957203748519919634294261907019046993587208000835170534245911328234879379261596429665869844886555428744093980352041193124320202673107074 (-248543034318830019/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_16 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452410341988282131806303842256367410287766386073617477229872842172189093011182014739255718982269978458855728355204162230925264087084913300415904936466248987910684799641027118683664777247210786295305308470036495331568675476790948766346480371335298 (-994093241352712593/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_17 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3449500040204575183587520427063753383742367923415939650575917353435968127399208168357122319164723105892604117707539225946851234128285060943003867717651358826322985954457185129063819238994067368116031718600643813953252006171377694110695228487434499 (-496627613690021559/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_18 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3453764287528264699782908949638760880731082584187732121133627404901953612638220560892588700185905824686843924301394663331985157320947643916804553431970645802235929768929825130896062466694335419686270302352871093767976302264673501027261275646804097 (-994483104367130553/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_19 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3435820582548591341665928994251790551263910193312013283585638458239258873528597994394002810969439408933330823055582227358680361417781901389912068522492781680047342294415584037058292097634926640967363767057512793945700514202640405265959070370418817 (-247329084707409453/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_20 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3453121657637295622174949574890398290756910659977633957641248901259226592969024836094829449462398085000398170889636035048412689306555391409790885538544769016756067286433925967414377147922185859787212395914930399406451758012034996104485743270494465 (-248574515130567093/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_21 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3452544014840116299546462985132737402066822616072763678367098185639957258382431399857210966294644371951067760667521263381238573760212551011617928198187911572768454056193963263003413647306505930643704603657457962188290519018264856901555715182362885 (-994131722886520419/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560030_22 : ReplayLeaf 172 8 := (decodeReplayLeaf 16 3447924852029464176500705017773633330801386559335197106629873623488805437760558695306512030125310340470435070603895544459629411404185220441001179401879162132247723433095973957219652018191287556055335722645398207643471149404983777085562754284847367 (-992801672789466009/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560030 : ChartTree 172 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_1))
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_3)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_4)
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_5))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_7))))
        (.leaf leaf_relativeHlawka320Band0BoxCap560030_8))
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_9)
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_10))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_11)
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_12)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_13)
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_14))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560030_16))))
        (.leaf leaf_relativeHlawka320Band0BoxCap560030_17)))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band0BoxCap560030_18)
        (.leaf leaf_relativeHlawka320Band0BoxCap560030_19))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560030_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560030_21))
        (.leaf leaf_relativeHlawka320Band0BoxCap560030_22)))

private def supportIndex_relativeHlawka320Band0BoxCap560030 {n : ℕ} (start : ℕ) (h : start+n≤172)
    (j : Fin n) : Fin 172 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560030_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560030.support (supportIndex_relativeHlawka320Band0BoxCap560030 0 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560030_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560030.support (supportIndex_relativeHlawka320Band0BoxCap560030 64 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560030_through172 : ∀ j : Fin 44, ((model_relativeHlawka320Band0BoxCap560030.support (supportIndex_relativeHlawka320Band0BoxCap560030 128 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560030 : ∀ j, ((model_relativeHlawka320Band0BoxCap560030.support j).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560030 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560030_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560030 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560030_through128 a
    rwa [hEq] at hValid
  by_cases ht172 : j.val<172
  · let a : Fin 44 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560030 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560030_through172 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560030_0_valid : leaf_relativeHlawka320Band0BoxCap560030_0.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560030_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_1_valid : leaf_relativeHlawka320Band0BoxCap560030_1.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560030_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_2_valid : leaf_relativeHlawka320Band0BoxCap560030_2.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560030_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_3_valid : leaf_relativeHlawka320Band0BoxCap560030_3.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560030_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_4_valid : leaf_relativeHlawka320Band0BoxCap560030_4.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560030_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_5_valid : leaf_relativeHlawka320Band0BoxCap560030_5.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560030_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_6_valid : leaf_relativeHlawka320Band0BoxCap560030_6.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560030_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_7_valid : leaf_relativeHlawka320Band0BoxCap560030_7.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560030_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_8_valid : leaf_relativeHlawka320Band0BoxCap560030_8.Valid model_relativeHlawka320Band0BoxCap560030 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560030_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_9_valid : leaf_relativeHlawka320Band0BoxCap560030_9.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560030_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_10_valid : leaf_relativeHlawka320Band0BoxCap560030_10.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560030_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_11_valid : leaf_relativeHlawka320Band0BoxCap560030_11.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560030_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_12_valid : leaf_relativeHlawka320Band0BoxCap560030_12.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560030_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_13_valid : leaf_relativeHlawka320Band0BoxCap560030_13.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560030_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_14_valid : leaf_relativeHlawka320Band0BoxCap560030_14.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560030_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_15_valid : leaf_relativeHlawka320Band0BoxCap560030_15.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560030_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_16_valid : leaf_relativeHlawka320Band0BoxCap560030_16.Valid model_relativeHlawka320Band0BoxCap560030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560030_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_17_valid : leaf_relativeHlawka320Band0BoxCap560030_17.Valid model_relativeHlawka320Band0BoxCap560030 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560030_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_18_valid : leaf_relativeHlawka320Band0BoxCap560030_18.Valid model_relativeHlawka320Band0BoxCap560030 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560030_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_19_valid : leaf_relativeHlawka320Band0BoxCap560030_19.Valid model_relativeHlawka320Band0BoxCap560030 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560030_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_20_valid : leaf_relativeHlawka320Band0BoxCap560030_20.Valid model_relativeHlawka320Band0BoxCap560030 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560030_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_21_valid : leaf_relativeHlawka320Band0BoxCap560030_21.Valid model_relativeHlawka320Band0BoxCap560030 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560030_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560030_22_valid : leaf_relativeHlawka320Band0BoxCap560030_22.Valid model_relativeHlawka320Band0BoxCap560030 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560030_22 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560030 : tree_relativeHlawka320Band0BoxCap560030.Valid model_relativeHlawka320Band0BoxCap560030 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560030_0_valid,leaf_relativeHlawka320Band0BoxCap560030_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560030_2_valid,leaf_relativeHlawka320Band0BoxCap560030_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560030_4_valid,leaf_relativeHlawka320Band0BoxCap560030_5_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560030_6_valid,leaf_relativeHlawka320Band0BoxCap560030_7_valid⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560030_8_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560030_9_valid,leaf_relativeHlawka320Band0BoxCap560030_10_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560030_11_valid,leaf_relativeHlawka320Band0BoxCap560030_12_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560030_13_valid,leaf_relativeHlawka320Band0BoxCap560030_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560030_15_valid,leaf_relativeHlawka320Band0BoxCap560030_16_valid⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560030_17_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560030_18_valid,leaf_relativeHlawka320Band0BoxCap560030_19_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560030_20_valid,leaf_relativeHlawka320Band0BoxCap560030_21_valid⟩,leaf_relativeHlawka320Band0BoxCap560030_22_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560030 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(513/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560030.orders model_relativeHlawka320Band0BoxCap560030.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560030,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560030.orders model_relativeHlawka320Band0BoxCap560030.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560030.orders model_relativeHlawka320Band0BoxCap560030.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560030.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560030_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560030.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560030.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560030,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560030.signs i (model_relativeHlawka320Band0BoxCap560030.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560030 p (16/5 : ℝ) (513/160:ℚ) (513/353:ℚ) supportGridRelative513d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative513d160n64,support_relativeHlawka320Band0BoxCap560030,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560030 valid_relativeHlawka320Band0BoxCap560030
private def model_relativeHlawka320Band0BoxCap560031 : ChartReplay 64 87 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative513d160n64 (by decide) (513/353:ℚ) 109822187036240001953474473741895383017282329712690427592298993764275028453928749847946654804854830224137778813531595091010827699475319119751168375489513310992015512491698944357386576638067316691070330547716117480623009330021169654677478691164079754158348800359339694975243694500770380890695599876449663853467553977968836103819666574019028167006068837408478710304717532690292775120909496548857884984757966914358912888422828024781573842834444678605853161781688501997790261093361972855499127397250959980327375296977383373409942545594521486021785704002998546573570012985691928299614510135497142447663496074117529119562756028578683635900341356856414392907360246403018738321936333293206698796933448101098461212111883476004750144470395656752272951764904884234087008833093754199038628807136918570026813910207198273663656618396413705993160264747959491869890987289454068749679739016260008676515318304175711169001651478980201525315602989659266208852331129567149747210800531449081008671233468529007329351685575293207315261800049633351132740343361271837951867610285003793835084824034791524276812798690029355455875834237845208354470431140819015251192836195393185102132391898956268513295203428487761855754525646778088393764954362581099989534591084825488142335760780142839805820179226945798585651750258219641134101085337945715714640608464504747350365028745334362119899591370724690994009964929916726181132348033830925227179065927507492877456308969457726123162835147722065763495411246718232370414962700073161757195286587049307166443439600213346932495339594713513803893211495468875010701040090862450321244518953592863685192855705026466554612928186662341217303390881272592317948348811576819824362781786376247914846753735591826128223155564965868247238103090191622814934469932369280439303687221553485115148665921896042721807342994126550230856076103251542154183764833890078215237812681432065010021864002256493513085819462053484448983188473731232900237174324852522111760048103204703523101322843825296709374755790811959504499610393322271925905400962783526229088933873627545631412043315944380925309316338063848721112208837971894877066957298501417605761982241445608671328020526501151204199925128925485929560312767123378713288305941461764822271524326620598377454558357974736345568 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560030_6,cap_relativeHlawka320Band0BoxCap560030_0,cap_relativeHlawka320Band0BoxCap560030_1,cap_relativeHlawka320Band0BoxCap560030_4,cap_relativeHlawka320Band0BoxCap560030_7,cap_relativeHlawka320Band0BoxCap560030_2,cap_relativeHlawka320Band0BoxCap560030_3,cap_relativeHlawka320Band0BoxCap560030_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560031_0 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3452590430471832428091341002185333440465288666242824355300667446588406272945892939246234728613470625378232583350669077000735771771204164846321576901085294558931533508601904148095685206531783307767918146884873279459327331828153385721345133236650240 (-994145090886981597/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_1 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3449412809031389358883106088578745221582573066311847002328304357792522913867007065079765122575141263682469526101939499478308286904955995697336885914074247615085010808399550544484975216774488431260863632473657892072628510710125051268862406468239616 (-993230096618519869/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_2 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3453161405254579695572850358158408619188867463277759283961116164371634369215386035266990760530633882854052620163075872057972222434938482734341050532485752792892735911232323227079063969832476128771137088063602576976287465516976371952090598643269889 (-994309492178293269/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_3 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3446494354558160980180233694821384161281194086775436300036774074280288697929503990703973290454083471098343758624222967166645297246224551247195452502765557274735192713167287324388931262116334974345715398400470486303784599169352863967054986441703554 (-992389789538163841/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_4 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3452432481879953890657939384017398155582693649777835078574157603138646905017745041718444982019499234654411631653319300758464083651490324949086870372302595121790877816871889640023126466427897790973595648494740528433808438772477016691421780483178752 (-994099599683139653/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_5 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3453105222023595990866128315159801108250947525139870741868720959134102721640532357167140566933192754301711087159381096812790640921803762199460368664734540922055640733617806173481124957945406272688640960139302146135595102701850463524897301422289024 (-248573328831979739/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_6 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3452653229623386562847450034402482671978764906711139023071402240268887665542374035213887353611227041247436003836653488990589274076027164652759879178248355348897308556004819728558025627592896275888875407363925818184756424451141750543558996451328256 (-994163184487873903/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_7 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3453403745904124625406357566081615416836178385972894524737317905921995312642507402523366781723458920211645182633270755985456721356208766088633391548402442424145173134786306985201722135050055044381841009389571648807922696446756152792404459520721153 (-497189631290819769/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_8 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3450223597911337089231299549283630337276998474083317255813325787290593596462883440760985139316315690707421974089191848173869651204632351771855937415044653582025006100913187654734556731342962166048135960569431067727789381676052111727519079520542850 (-496731782522148417/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_9 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3453576853810065611910319084027993935534982520584350361552782671363680585315350360399697161210261159398972403459241756025912625755111843655533087294827991971922434054552249265042777329650324162105076018971269355463117832602965727547619872238125184 (-497214560587291717/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_10 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3451936574353440060849607606991276562187210018529177160568474818058641794665308214836993869446793696586147194213319196125335410331329103118113592114904168049946470119281171444369072427835945395847316167049564966828561099599505844121357699135504645 (-496978404802978883/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_11 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3453828988105808979151441699751027760936653234688431622882004202431492968694083978797318311359302980728514099380994740402140242520139993944068728716705462410133309851215019335054996216617522868754962991072484620747196772886868741353232570388250885 (-248625430197603943/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_12 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3452536330995359479574134745697032358036870175522223989490914964396576292496875314577287406362447018863962817493903575656231276187869342524561330856006664354874918722128944843405590795211792990356116443304750245803873397398988735522181336467947650 (-124266190220642227/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_13 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3449938852857507942211832128775400006466618301180338740324770765873284016984038032627191360306224299556482411404224089441276630186924071500441374961760694448736247230557811569506377152751685980854795251680291252381763501306393716612018583622058240 (-496690793449837197/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_14 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3452880437005800299893808931804459643391538007159397757168039879066477057600444214448490590554359945315823571566118275545840969975172065183236774178508110668235857071047797166737471466237166442416062635468531676401826300997278896469521928815313152 (-994228584399243003/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560031_15 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3451923837403995641496051292633856618967931982036292197097920904205545053419725840182645560470231430177175929606773089030315769682875020375651798346322376020609862442254218073898095505430385859827636313735302585468588240793034825518607409509871744 (-993953148435894391/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560031 : ChartTree 87 8 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560031_0)
            (.leaf leaf_relativeHlawka320Band0BoxCap560031_1))
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560031_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560031_3))
            (.leaf leaf_relativeHlawka320Band0BoxCap560031_4)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560031_5))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560031_6)
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560031_7)
            (.leaf leaf_relativeHlawka320Band0BoxCap560031_8)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560031_9)))
    (.split 1 false
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560031_10)
          (.leaf leaf_relativeHlawka320Band0BoxCap560031_11))
        (.leaf leaf_relativeHlawka320Band0BoxCap560031_12))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560031_13)
          (.leaf leaf_relativeHlawka320Band0BoxCap560031_14))
        (.leaf leaf_relativeHlawka320Band0BoxCap560031_15)))

private def supportIndex_relativeHlawka320Band0BoxCap560031 {n : ℕ} (start : ℕ) (h : start+n≤87)
    (j : Fin n) : Fin 87 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560031_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560031.support (supportIndex_relativeHlawka320Band0BoxCap560031 0 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560031_through87 : ∀ j : Fin 23, ((model_relativeHlawka320Band0BoxCap560031.support (supportIndex_relativeHlawka320Band0BoxCap560031 64 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560031 : ∀ j, ((model_relativeHlawka320Band0BoxCap560031.support j).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560031 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560031_through64 a
    rwa [hEq] at hValid
  by_cases ht87 : j.val<87
  · let a : Fin 23 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560031 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560031_through87 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560031_0_valid : leaf_relativeHlawka320Band0BoxCap560031_0.Valid model_relativeHlawka320Band0BoxCap560031 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560031_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_1_valid : leaf_relativeHlawka320Band0BoxCap560031_1.Valid model_relativeHlawka320Band0BoxCap560031 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560031_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_2_valid : leaf_relativeHlawka320Band0BoxCap560031_2.Valid model_relativeHlawka320Band0BoxCap560031 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560031_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_3_valid : leaf_relativeHlawka320Band0BoxCap560031_3.Valid model_relativeHlawka320Band0BoxCap560031 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560031_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_4_valid : leaf_relativeHlawka320Band0BoxCap560031_4.Valid model_relativeHlawka320Band0BoxCap560031 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560031_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_5_valid : leaf_relativeHlawka320Band0BoxCap560031_5.Valid model_relativeHlawka320Band0BoxCap560031 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560031_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_6_valid : leaf_relativeHlawka320Band0BoxCap560031_6.Valid model_relativeHlawka320Band0BoxCap560031 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560031_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_7_valid : leaf_relativeHlawka320Band0BoxCap560031_7.Valid model_relativeHlawka320Band0BoxCap560031 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560031_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_8_valid : leaf_relativeHlawka320Band0BoxCap560031_8.Valid model_relativeHlawka320Band0BoxCap560031 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560031_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_9_valid : leaf_relativeHlawka320Band0BoxCap560031_9.Valid model_relativeHlawka320Band0BoxCap560031 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560031_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_10_valid : leaf_relativeHlawka320Band0BoxCap560031_10.Valid model_relativeHlawka320Band0BoxCap560031 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560031_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_11_valid : leaf_relativeHlawka320Band0BoxCap560031_11.Valid model_relativeHlawka320Band0BoxCap560031 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560031_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_12_valid : leaf_relativeHlawka320Band0BoxCap560031_12.Valid model_relativeHlawka320Band0BoxCap560031 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560031_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_13_valid : leaf_relativeHlawka320Band0BoxCap560031_13.Valid model_relativeHlawka320Band0BoxCap560031 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560031_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_14_valid : leaf_relativeHlawka320Band0BoxCap560031_14.Valid model_relativeHlawka320Band0BoxCap560031 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560031_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560031_15_valid : leaf_relativeHlawka320Band0BoxCap560031_15.Valid model_relativeHlawka320Band0BoxCap560031 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560031) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560031_15 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560031 : tree_relativeHlawka320Band0BoxCap560031.Valid model_relativeHlawka320Band0BoxCap560031 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560031_0_valid,leaf_relativeHlawka320Band0BoxCap560031_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560031_2_valid,leaf_relativeHlawka320Band0BoxCap560031_3_valid⟩,leaf_relativeHlawka320Band0BoxCap560031_4_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560031_5_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560031_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560031_7_valid,leaf_relativeHlawka320Band0BoxCap560031_8_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560031_9_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560031_10_valid,leaf_relativeHlawka320Band0BoxCap560031_11_valid⟩,leaf_relativeHlawka320Band0BoxCap560031_12_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560031_13_valid,leaf_relativeHlawka320Band0BoxCap560031_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560031_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560031 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(513/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560031.orders model_relativeHlawka320Band0BoxCap560031.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560031,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560031.orders model_relativeHlawka320Band0BoxCap560031.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560031.orders model_relativeHlawka320Band0BoxCap560031.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560031.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560030_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560030_5_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560031.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560031.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560031,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560031.signs i (model_relativeHlawka320Band0BoxCap560031.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560031 p (16/5 : ℝ) (513/160:ℚ) (513/353:ℚ) supportGridRelative513d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative513d160n64,support_relativeHlawka320Band0BoxCap560031,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560031 valid_relativeHlawka320Band0BoxCap560031
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(513/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560030 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560031 p ha hb X h he ht

#print axioms solution
