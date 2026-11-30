-- Prove2me | solution 1 for Hlawka330.b0r15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:55:03.617164+00:00
-- url     : https://prove2.me/submissions/bdb4fa04-879e-4197-8262-db9d51304d5d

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

def gridExponentsRelative133d40n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224202940460, 10224202940463), (10449894405970, 10449894405973), (10677061500541, 10677061500544),
  (10905691631365, 10905691631368), (11135772497313, 11135772497316), (11367292078040, 11367292078043), (11600238623640, 11600238623643),
  (11834600644831, 11834600644834), (12070366903616, 12070366903619), (12307526404417, 12307526404420), (12546068385626, 12546068385629),
  (12785982311563, 12785982311566), (13027257864818, 13027257864821), (13269884938942, 13269884938945), (13513853631476, 13513853631479),
  (13759154237298, 13759154237301), (14005777242265, 14005777242268), (14253713317137, 14253713317140), (14502953311765, 14502953311768),
  (14753488249535, 14753488249538), (15005309322039, 15005309322042), (15258407883980, 15258407883983), (15512775448284, 15512775448287),
  (15768403681415, 15768403681418), (16025284398879, 16025284398882), (16283409560908, 16283409560911), (16542771268320, 16542771268323),
  (16803361758538, 16803361758541), (17065173401764, 17065173401767), (17328198697302, 17328198697305), (17592430270018, 17592430270021),
  (17857860866941, 17857860866944), (18124483353978, 18124483353981), (18392290712761, 18392290712764), (18661276037606, 18661276037609),
  (18931432532579, 18931432532582), (19202753508671, 19202753508674), (19475232381071, 19475232381074), (19748862666534, 19748862666537),
  (20023637980843, 20023637980846), (20299552036355, 20299552036358), (20576598639634, 20576598639637), (20854771689161, 20854771689164),
  (21134065173123, 21134065173126), (21414473167273, 21414473167276), (21695989832861, 21695989832864), (21978609414632, 21978609414635),
  (22262326238893, 22262326238896), (22547134711633, 22547134711636), (22833029316709, 22833029316712), (23120004614088, 23120004614091),
  (23408055238142, 23408055238145), (23697175895997, 23697175896000), (23987361365932, 23987361365935), (24278606495825, 24278606495828),
  (24570906201649, 24570906201652), (24864255466011, 24864255466014), (25158649336732, 25158649336735), (25454082925473, 25454082925476),
  (25750551406400, 25750551406403), (26048050014880, 26048050014883), (26346574046228, 26346574046231), (26646118854479, 26646118854482),
  (26946679851197, 26946679851200)
]

def supportGridRelative133d40n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative133d40n64[i.val]!⟩

theorem supportGridValidRelative133d40n64 : supportGridRelative133d40n64.Valid (133/93:ℚ) (133/93:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0150_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0150_0_valid : cap_relativeHlawka330Band0Box0150_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0150_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0150_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0150_1_valid : cap_relativeHlawka330Band0Box0150_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0150_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0150_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0150_2_valid : cap_relativeHlawka330Band0Box0150_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0150_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0150_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0150_3_valid : cap_relativeHlawka330Band0Box0150_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0150_3) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0150_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975233367139/5000000000000:ℚ),(1746/78125:ℚ),(1746/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0150_4_valid : cap_relativeHlawka330Band0Box0150_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0150_4) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0150_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0150_5_valid : cap_relativeHlawka330Band0Box0150_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0150_5) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0150_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0150_6_valid : cap_relativeHlawka330Band0Box0150_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0150_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0150_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(253457/100000000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0150_7_valid : cap_relativeHlawka330Band0Box0150_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0150_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0150_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0150_8_valid : cap_relativeHlawka330Band0Box0150_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0150_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0150 : ChartReplay 64 89 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n64 (by decide) (133/93:ℚ) 327222097022364366933823480968461039795498103614237801748208738788290370224275348334666904421756657603252957254025100172541135382543188520481675419366465080520526258148054339954798342672985141540156252653452311415245027249368723897242945787716431772535280796439588058601655519295028169135083768879245827328667824637331619709046006318109921647250935442951723923155438246224524591629765285332358985727156769642078149329933962070869631769264457725815790120459408566164343288370666286714087920554722635889898652636934622472099402746241865007577426452319789482722644108904771380033251371461779696253756583939763050604378814114917280647234713907043962743415169886231524906498358284053737007327373391110208645951050439684275832750627136232507278389664631894266889025402497219266265891580568829262803366634999910677999347147048169432199313790484857852233783262588436655048414408831589432039651801324150717589494291833680736460269837825391577090555605537484245410371980854394620526390972474967235740420334274928598114467318820620466811396284921707634232388097640407593349144334614528873934619959421514234999971849984829349102127720785898443546732114572524020035014060996321716700101985674700160844147278935267579318173396266722848671570239545812491862570496768564797315971989684333364355663738844627048280152135535175408857783328576338770229334736220945233814392371685041607376218711860946001847089125013687693253391953686862835631873865819060838215121184153621889286573235657545660527130707671495071691068939141563547849182478229670547398110315607767109317561588004018986773754286290169800584414245470015523595949462507948731397238942589635195570642574760699581418679114812515981082416673083407367812579488304272565243614962029364390164506381788911876276467919393547258303008570656786785863466539875043526522999220709530530807606967956061528767867857219395149669865583458868247403064905804929118475817187144820518075912082824156922287477559535120169259329303614779637735632560534523028178138703665361030652462414791743513095359584978390052234270900166855157727066164056217001999563505109779399116231878166765518483098020589938695086412011444433224412704050284007986897346206137847735404909511943197246237232795434343886879065620890415532799172544358456680028270252487041583738651081406801449241524956584226512927 j.val
  caps := ![cap_relativeHlawka330Band0Box0150_0,cap_relativeHlawka330Band0Box0150_1,cap_relativeHlawka330Band0Box0150_2,cap_relativeHlawka330Band0Box0150_3,cap_relativeHlawka330Band0Box0150_4,cap_relativeHlawka330Band0Box0150_5,cap_relativeHlawka330Band0Box0150_6,cap_relativeHlawka330Band0Box0150_7,cap_relativeHlawka330Band0Box0150_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0150_0 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3635577077936030197335040177750765808093055871944085874389867523507152261266217645930324542191263375850627554869678954702998785564227553461103327741173069413361158614953779467821898326845246364476259230838547931344772203658595543987129312025411840 (-523417289185701033/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_1 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3633821019869427633255147687872295535317999764343206095991624088724992361220639943903073753560595785555134857862411323114877209021818010925516577185851422289280305202304602752416637030131699500467388035503110706846034915942813279047978163854541056 (-418531585182602493/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_2 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3640431965475657058824972803737487803666511278952961903572981188071387621933110903431207723650562508042832828686496174194784824315148882644493980826587407920078164022444686275661643892672936529160200424052276534106365148809590173165795744887767298 (-1048232528592958167/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_3 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3640331736883712850843040341544687123975950564418467504444068175584105715226200431860535743369639018818363240196993169420479031462980280716271955373837463465282168016536389685230602437534505119112459396388522668350692793064571285928434651678015749 (-41928146481407457/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_4 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3641465533759685138622821226816619352349579173289763057751499260439928860303233037252863295403695763763217427685842191324743157026704595949405406643449911042646099471489876259255906161408481834971273638165193674960247922487858294080621034646700289 (-1048530134308011429/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_5 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3641137524752835909848385106394077287765563069582814062949335462747346214842607227503526905503871609685469624205332105807201012761815064217932693651910498341865465948395138148746333354934770644904302464562970575749588749019027729048869896582234374 (-209687133418929681/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_6 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3641501296196467221796984985789265407047999877789868439947319292291834651267367188909036579233621645654428110741601028142218664144003381102755004714688312163757604246287204720333540831883070653896295371342533791231063795568706393112766981955813634 (-2097080812346002059/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_7 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3639243313762201996987671698320683434975982559319773033679912807753709495920462205618518422971476902288537749907852817201877055570908180912051327086112146498920243210369351844857585394592772537813181816221759437706672420936008880360981988105752705 (-419156102902771317/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_8 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3641154194788918212394425440071505993555870279977027620213890436994459208469698074347878403244477499768775308141550877787674920796473112575108642785441394142797008996353649561367817840125666029896608847538216127247289328939492355553338410752180488 (-2096880985296967119/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_9 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3641012812045396539271903490112499429638510547797597408064126060200239207794502504425017166740589467735835033802859609490926755699684672741536950104661216825891109073607956859140881748858974890407401480481933028899382004448417480421927828700971137 (-2096799511387078623/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_10 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3640865829211627883184182575224690564891373822563594100427272336577886876101897711968455124501896298142083452767585456022435035517236337124334806765098823990166924294077833600158636582626982109250597322759130829450362101711329792631907702924280069 (-2096714900533075389/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_11 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3640443113562286840712219619462985442211527609082269596672538656459236431894920345778738701774525652579298287456513406283611060826004621127851058548958547397896198495742434555245251038434896414908942954957159806232250120282550173791901170943557893 (-41929428908782743/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_12 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3641217593019893604522099000879472931045946911231716342195966297966697182395087431692353080760588044042305083596177640222609212743342155789604358995658029409488161290610901845336363233384279672567947635604902888849819452092282821000613867053809923 (-2096917453655958423/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0150_13 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3641179408218492619345940292603984496552856560003627883217594151660692637731330427374625683115575917234087365232984810242703123231889387003500698513178866688108430020358937046942137056999015425482634136888322380976226981048349391358968201797075204 (-1048447741668353679/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0150 : ChartTree 89 9 :=
  .split 1 true
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0150_0)
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band0Box0150_1)
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band0Box0150_2)
          (.leaf leaf_relativeHlawka330Band0Box0150_3))))
    (.split 2 false
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0150_4)
        (.leaf leaf_relativeHlawka330Band0Box0150_5))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0150_6)
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0150_7)
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0150_8)
              (.leaf leaf_relativeHlawka330Band0Box0150_9))))
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0150_10)
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0150_11)
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0150_12)
              (.leaf leaf_relativeHlawka330Band0Box0150_13))))))

private def supportIndex_relativeHlawka330Band0Box0150 {n : ℕ} (start : ℕ) (h : start+n≤89)
    (j : Fin n) : Fin 89 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0150_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0150.support (supportIndex_relativeHlawka330Band0Box0150 0 (by decide) j)).witness).Valid supportGridRelative133d40n64 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0150_through89 : ∀ j : Fin 25, ((model_relativeHlawka330Band0Box0150.support (supportIndex_relativeHlawka330Band0Box0150 64 (by decide) j)).witness).Valid supportGridRelative133d40n64 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0150 : ∀ j, ((model_relativeHlawka330Band0Box0150.support j).witness).Valid supportGridRelative133d40n64 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0150 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0150_through64 a
    rwa [hEq] at hValid
  by_cases ht89 : j.val<89
  · let a : Fin 25 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0150 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0150_through89 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0150_0_valid : leaf_relativeHlawka330Band0Box0150_0.Valid model_relativeHlawka330Band0Box0150 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0150_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_1_valid : leaf_relativeHlawka330Band0Box0150_1.Valid model_relativeHlawka330Band0Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0150_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_2_valid : leaf_relativeHlawka330Band0Box0150_2.Valid model_relativeHlawka330Band0Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0150_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_3_valid : leaf_relativeHlawka330Band0Box0150_3.Valid model_relativeHlawka330Band0Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0150_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_4_valid : leaf_relativeHlawka330Band0Box0150_4.Valid model_relativeHlawka330Band0Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0150_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_5_valid : leaf_relativeHlawka330Band0Box0150_5.Valid model_relativeHlawka330Band0Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0150_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_6_valid : leaf_relativeHlawka330Band0Box0150_6.Valid model_relativeHlawka330Band0Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0150_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_7_valid : leaf_relativeHlawka330Band0Box0150_7.Valid model_relativeHlawka330Band0Box0150 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0150_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_8_valid : leaf_relativeHlawka330Band0Box0150_8.Valid model_relativeHlawka330Band0Box0150 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0150_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_9_valid : leaf_relativeHlawka330Band0Box0150_9.Valid model_relativeHlawka330Band0Box0150 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0150_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_10_valid : leaf_relativeHlawka330Band0Box0150_10.Valid model_relativeHlawka330Band0Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0150_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_11_valid : leaf_relativeHlawka330Band0Box0150_11.Valid model_relativeHlawka330Band0Box0150 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0150_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_12_valid : leaf_relativeHlawka330Band0Box0150_12.Valid model_relativeHlawka330Band0Box0150 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka330Band0Box0150_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0150_13_valid : leaf_relativeHlawka330Band0Box0150_13.Valid model_relativeHlawka330Band0Box0150 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0150) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0150_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0150 : tree_relativeHlawka330Band0Box0150.Valid model_relativeHlawka330Band0Box0150 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band0Box0150_0_valid,⟨leaf_relativeHlawka330Band0Box0150_1_valid,⟨leaf_relativeHlawka330Band0Box0150_2_valid,leaf_relativeHlawka330Band0Box0150_3_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0150_4_valid,leaf_relativeHlawka330Band0Box0150_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0150_6_valid,⟨leaf_relativeHlawka330Band0Box0150_7_valid,⟨leaf_relativeHlawka330Band0Box0150_8_valid,leaf_relativeHlawka330Band0Box0150_9_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0150_10_valid,⟨leaf_relativeHlawka330Band0Box0150_11_valid,⟨leaf_relativeHlawka330Band0Box0150_12_valid,leaf_relativeHlawka330Band0Box0150_13_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0150 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0150.orders model_relativeHlawka330Band0Box0150.signs := by
    simpa only [model_relativeHlawka330Band0Box0150,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0150.orders model_relativeHlawka330Band0Box0150.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0150.orders model_relativeHlawka330Band0Box0150.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0150.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0150_0_valid
    · exact cap_relativeHlawka330Band0Box0150_1_valid
    · exact cap_relativeHlawka330Band0Box0150_2_valid
    · exact cap_relativeHlawka330Band0Box0150_3_valid
    · exact cap_relativeHlawka330Band0Box0150_4_valid
    · exact cap_relativeHlawka330Band0Box0150_5_valid
    · exact cap_relativeHlawka330Band0Box0150_6_valid
    · exact cap_relativeHlawka330Band0Box0150_7_valid
    · exact cap_relativeHlawka330Band0Box0150_8_valid
  have hExtra : model_relativeHlawka330Band0Box0150.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0150.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0150,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0150.signs i (model_relativeHlawka330Band0Box0150.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0150 p (33/10 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n64,support_relativeHlawka330Band0Box0150,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0150 valid_relativeHlawka330Band0Box0150
private def model_relativeHlawka330Band0Box0151 : ChartReplay 64 102 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n64 (by decide) (133/93:ℚ) 1207520349326701585098958309909671060170035280006233997971633853561995787132751482716522217469602965795671218062498986625953209399091074471318898185703182792282066044933051021367289219121687388488621363771581331706968230265116458183138747317220885148870498629251060123878689228171538623714210554640483832184557864990946436459894234196265997008853684531119302517046615275507428675851153907775654728038435512678745907535466027860569354824394163563112282656160410546520931927055884284918998906365403980529623062289923573682439970869962152232838414521695902835106403514211135958912130777988686458729156305478157155830943091263979407158839791503151800482687835161285919627157247703658312879578703539991507607153404683486839479866351459263138997843552506775269981725942769271902147082274064549574171277166839111763195149096976524535335638989788721677005323723812570885361011846142601543306263222021205390210418799668476568538818637363926488257577494790391260635091636239119097197272182591578663565609514739402762755995375999815361530742169270402387949271320475104611824012708329148266938973456607357952212653364091443283265590152544390512349947390857406997702697828027039162218556845975077299373553276757487048486952570646148251324993391347744099554991060889001844223657702870198773968622348572074864636598294184076219760740631890013171440558539904336767151072781538613675196613794581074295328457688028855955482434953236260552158366179786586500429375654377932788399353978871605888391656890541704895459211255283806758889846093154014091077598619931196159190170958778219490172181834897600330745320715122627604177166522330918588718525962207468727081481282917072207252703991977802184617594078776774610858342283897543912202202106834783974794876899312503249619906284252306213904393748370685308888379461647537298316318243262126883672750321254851501968958492703583281418643704214458813461369349716807809215073841747120838716904895615653677584762933555578419860796230198561481302484825987456892177417240331753086185287080375269878666095618405863896931175347904853388556351061608828613341344404895394367944364607279207702499437398919575349485201219012469126528170428127487018152934446798299074096187431178786935891377995898135979490871495221138691015605757510201504723321481105248600477801398835828190113480064724298648805337680240422932049902024821393926429425765737679371727334035319403122910908682921017777161968071287122617215272600214967593761741574001588291120296114929080195804266652034564772839417752675000677529218007595993573739520064190076066082874311000888821977506565770322709422154447952133301291399346298559478719591531743622543353188043659605 j.val
  caps := ![cap_relativeHlawka330Band0Box0150_8,cap_relativeHlawka330Band0Box0150_2,cap_relativeHlawka330Band0Box0150_7,cap_relativeHlawka330Band0Box0150_3,cap_relativeHlawka330Band0Box0150_1,cap_relativeHlawka330Band0Box0150_5,cap_relativeHlawka330Band0Box0150_6,cap_relativeHlawka330Band0Box0150_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0151_0 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641708395347857120501837407269177395428418441953072620751660710906763422464963581271790850352663514798499025865611730278461505141913415430414602268841578260198640645302098543740734114183257834494791763217033370096618394486434804057005944926015619 (-2097200125328051289/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_1 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641708004643886818326866865223535503641828678456770735849164276687313300553395851852671946688848469076471166330779953357682640833866537266208719595154245346823331580801334247614485307391896490905174991595465122411920066300340406846073226107375745 (-419439983119298667/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_2 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641542450348045777594241790731012544255292127185356648869828670389717638316944247986321960799837667834655691701506346476001059463422028516594884364967682064049757005444486974323417305599142581874165625214712676320319373312573083870637155870376065 (-262138071975096147/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_3 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641542111737937851521209080567582309242462280318351156481022971475750609621741840163939393516727782969668541614479839172894494839315942523458251554202470597433011321000126399467070951649551018524495759314697233383477974404270235982877834152071297 (-2097104330313003549/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_4 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3633318939220176854646689608550591119611898210320104807898041754394789654672843838159779161463945589707801036637436521835938382004137865396203762847001877826671476165658449142447013017768591479317437753216922863933540131634996818043794680746262657 (-1046184368378378517/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_5 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641429120149618235104616763240888441614462428041275988250038630790103030658282554675604871754916968510192418002485397401644815470614468128231213454944457638694062500100922885872939761625914154977255204553653506384047817239417382598540348406935683 (-1048519635243832137/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_6 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641428729445647251719143293766307810652412128234768555106197361054282100888569441691210878314061679410801113243768715984253928878315785547107375728295127181561715044462771857500364022705044878499735345223697353287240920460378876801066630348972161 (-419407812237140043/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_7 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3629846883267431120152800976140324835195565764673412549025126696493478444784738019037964547888875291646225117936853992731083533847277723706195333022645321470056155207938004712244646051843300871726129513118336577244358849619452061100657223860768897 (-1045184636890947867/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_8 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641729753831587541323217747175158102965750777691649838434366080796145588129051913984941290939563845546156089253754301026763701080373978613219385802240349112162463863968571488855391470161459042170942730683039337331496995637283707672781011542397059 (-131075776107403701/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_9 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641594622351596089072102456374033457649868748754803183765478974461136104930127952798775203059184040391998273554182382179881506690791794543089958286215946540243298426168200145937752508941476133345893750445610447360409427982076734641347122648440960 (-2097134559946045449/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_10 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641902679409009366741098816925894672621454707485304177592246494148688617531907124295668107654942122019166085295131959765009397655803656307420718825005366607216445035975988017857109920177853199367222907647590409399287714019121304581196690741166343 (-524327999595895107/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_11 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3636877653313617991322243877328612454569314282784336721003334219509606578510768386635571680352471720019799408366731840558843358934824169496848960651276765585692934953167303869712031735571443476717762005903605179344904040692002261946295298797240583 (-2094418150411251507/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_12 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641951126701372723112662605895800447010985053268781545983903667668061345401626397377629147679957298870752000738735537103055412169525704950110478269578356608224671277064696725805380141242363402667537182576692838009875206810082514877716038150160647 (-2097339907843692111/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_13 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3636849184017621695035805548741310960776148960519077959319607116606502312787813493989383319204852983652564486877213359338578680426807930442309633223078880297593109475464177497956534961478481637551175863554544481515498691495677153485107891200491783 (-523600441478334123/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_14 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641823939535452334533765203395414098899216488203631296407272334683109831723275911004443328191804201478231471138023120870337617625491438772012645519197542471798423749402673316817612245306504103750320377733084270486109921064582107618192042313810181 (-1048633319285732913/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_15 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641936201809693566166344943983177270635865118615500737998110818842294327611114369043477649299470088736366400684653870393349316545480539681101841688133300789235008189477670044543066929845932788816448085619835030711193451937182096874132813269880960 (-2097331301991027519/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_16 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3640263493923501322043243221524139314851037296929796333734330987108057227661487294274645325035042815930522563055308737275290955202616388607966923160331281846259614909738139411390825544759403039033705435563622207056437212874798514495544639036227847 (-2096368017071596089/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_17 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3640436263219334975957520143507667453832188385964983963654956737751900820509384054098298807778767071823288864846494782429135770828206378258862029208794458907712392875534718809495359897028103162174089268165812039974628417490544803256833023410340103 (-1048233747960566379/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_18 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3638269575279550638492803727170071549920669347190553492395002168681638460108863348139901131803314757049368916423759799598593458424207198501795869711719433050423204738827587488518143433219207219268976542058910627246757452595980005218711716717822215 (-41904394413004899/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0151_19 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3641392602351825266624501194554054534171315534754627114419784893531717690664534956023064538531369052645820890955944267860993658883346458602695948511632366266284656332129378736430505417489265674957067194530766823019253505959907290929813965024428293 (-1048509117285279663/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0151 : ChartTree 102 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0151_0)
            (.leaf leaf_relativeHlawka330Band0Box0151_1))
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0151_2)
            (.leaf leaf_relativeHlawka330Band0Box0151_3)))
        (.leaf leaf_relativeHlawka330Band0Box0151_4))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0151_5)
          (.leaf leaf_relativeHlawka330Band0Box0151_6))
        (.leaf leaf_relativeHlawka330Band0Box0151_7)))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0151_8)
            (.leaf leaf_relativeHlawka330Band0Box0151_9))
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band0Box0151_10)
              (.leaf leaf_relativeHlawka330Band0Box0151_11))
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band0Box0151_12)
              (.leaf leaf_relativeHlawka330Band0Box0151_13))))
        (.leaf leaf_relativeHlawka330Band0Box0151_14))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0151_15)
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band0Box0151_16)
              (.leaf leaf_relativeHlawka330Band0Box0151_17))
            (.leaf leaf_relativeHlawka330Band0Box0151_18)))
        (.leaf leaf_relativeHlawka330Band0Box0151_19)))

private def supportIndex_relativeHlawka330Band0Box0151 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0151_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0151.support (supportIndex_relativeHlawka330Band0Box0151 0 (by decide) j)).witness).Valid supportGridRelative133d40n64 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0151_through102 : ∀ j : Fin 38, ((model_relativeHlawka330Band0Box0151.support (supportIndex_relativeHlawka330Band0Box0151 64 (by decide) j)).witness).Valid supportGridRelative133d40n64 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0151 : ∀ j, ((model_relativeHlawka330Band0Box0151.support j).witness).Valid supportGridRelative133d40n64 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0151 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0151_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0151 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0151_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0151_0_valid : leaf_relativeHlawka330Band0Box0151_0.Valid model_relativeHlawka330Band0Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0151_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_1_valid : leaf_relativeHlawka330Band0Box0151_1.Valid model_relativeHlawka330Band0Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0151_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_2_valid : leaf_relativeHlawka330Band0Box0151_2.Valid model_relativeHlawka330Band0Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0151_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_3_valid : leaf_relativeHlawka330Band0Box0151_3.Valid model_relativeHlawka330Band0Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0151_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_4_valid : leaf_relativeHlawka330Band0Box0151_4.Valid model_relativeHlawka330Band0Box0151 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0151_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_5_valid : leaf_relativeHlawka330Band0Box0151_5.Valid model_relativeHlawka330Band0Box0151 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0151_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_6_valid : leaf_relativeHlawka330Band0Box0151_6.Valid model_relativeHlawka330Band0Box0151 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0151_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_7_valid : leaf_relativeHlawka330Band0Box0151_7.Valid model_relativeHlawka330Band0Box0151 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0151_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_8_valid : leaf_relativeHlawka330Band0Box0151_8.Valid model_relativeHlawka330Band0Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0151_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_9_valid : leaf_relativeHlawka330Band0Box0151_9.Valid model_relativeHlawka330Band0Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0151_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_10_valid : leaf_relativeHlawka330Band0Box0151_10.Valid model_relativeHlawka330Band0Box0151 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0151_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_11_valid : leaf_relativeHlawka330Band0Box0151_11.Valid model_relativeHlawka330Band0Box0151 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0151_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_12_valid : leaf_relativeHlawka330Band0Box0151_12.Valid model_relativeHlawka330Band0Box0151 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0151_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_13_valid : leaf_relativeHlawka330Band0Box0151_13.Valid model_relativeHlawka330Band0Box0151 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0151_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_14_valid : leaf_relativeHlawka330Band0Box0151_14.Valid model_relativeHlawka330Band0Box0151 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0151_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_15_valid : leaf_relativeHlawka330Band0Box0151_15.Valid model_relativeHlawka330Band0Box0151 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0151_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_16_valid : leaf_relativeHlawka330Band0Box0151_16.Valid model_relativeHlawka330Band0Box0151 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0151_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_17_valid : leaf_relativeHlawka330Band0Box0151_17.Valid model_relativeHlawka330Band0Box0151 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0151_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_18_valid : leaf_relativeHlawka330Band0Box0151_18.Valid model_relativeHlawka330Band0Box0151 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0151_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0151_19_valid : leaf_relativeHlawka330Band0Box0151_19.Valid model_relativeHlawka330Band0Box0151 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0151) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0151_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0151 : tree_relativeHlawka330Band0Box0151.Valid model_relativeHlawka330Band0Box0151 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0151_0_valid,leaf_relativeHlawka330Band0Box0151_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0151_2_valid,leaf_relativeHlawka330Band0Box0151_3_valid⟩⟩,leaf_relativeHlawka330Band0Box0151_4_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0151_5_valid,leaf_relativeHlawka330Band0Box0151_6_valid⟩,leaf_relativeHlawka330Band0Box0151_7_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0151_8_valid,leaf_relativeHlawka330Band0Box0151_9_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0151_10_valid,leaf_relativeHlawka330Band0Box0151_11_valid⟩,⟨leaf_relativeHlawka330Band0Box0151_12_valid,leaf_relativeHlawka330Band0Box0151_13_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0151_14_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0151_15_valid,⟨⟨leaf_relativeHlawka330Band0Box0151_16_valid,leaf_relativeHlawka330Band0Box0151_17_valid⟩,leaf_relativeHlawka330Band0Box0151_18_valid⟩⟩,leaf_relativeHlawka330Band0Box0151_19_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0151 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0151.orders model_relativeHlawka330Band0Box0151.signs := by
    simpa only [model_relativeHlawka330Band0Box0151,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0151.orders model_relativeHlawka330Band0Box0151.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0151.orders model_relativeHlawka330Band0Box0151.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0151.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0150_8_valid
    · exact cap_relativeHlawka330Band0Box0150_2_valid
    · exact cap_relativeHlawka330Band0Box0150_7_valid
    · exact cap_relativeHlawka330Band0Box0150_3_valid
    · exact cap_relativeHlawka330Band0Box0150_1_valid
    · exact cap_relativeHlawka330Band0Box0150_5_valid
    · exact cap_relativeHlawka330Band0Box0150_6_valid
    · exact cap_relativeHlawka330Band0Box0150_4_valid
  have hExtra : model_relativeHlawka330Band0Box0151.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0151.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0151,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0151.signs i (model_relativeHlawka330Band0Box0151.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0151 p (33/10 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n64,support_relativeHlawka330Band0Box0151,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0151 valid_relativeHlawka330Band0Box0151
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(133/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0150 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0151 p ha hb X h he ht

#print axioms solution
