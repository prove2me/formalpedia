-- Prove2me | solution 1 for Hlawka330.b0r16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:55:08.167139+00:00
-- url     : https://prove2.me/submissions/7bc9c355-45cd-4c2d-ad33-5a95d82b370a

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
private def cap_relativeHlawka330Band0Box0160_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0160_0_valid : cap_relativeHlawka330Band0Box0160_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0160_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0160_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0160_1_valid : cap_relativeHlawka330Band0Box0160_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0160_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0160_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(253457/100000000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0160_2_valid : cap_relativeHlawka330Band0Box0160_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0160_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0160_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0160_3_valid : cap_relativeHlawka330Band0Box0160_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0160_3) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0160_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0160_4_valid : cap_relativeHlawka330Band0Box0160_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0160_4) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0160_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975233367139/5000000000000:ℚ),(1746/78125:ℚ),(1746/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0160_5_valid : cap_relativeHlawka330Band0Box0160_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0160_5) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0160_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0160_6_valid : cap_relativeHlawka330Band0Box0160_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0160_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0160_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0160_7_valid : cap_relativeHlawka330Band0Box0160_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0160_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0160 : ChartReplay 64 83 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n64 (by decide) (133/93:ℚ) 1587023765144458779210622114509567867608034507641783388164215369122440177891875234407701350902044728808878706233251009586106097607910086217600659429527159489452297893809468241912861636311388390242822399099310192060084613849887070842869135455765328950929464230027954139820055949880309025272090890556750541324112534038820282277048231270175582505644595558868229328165404711971011208455397194147401906069028552193875804055341662561441601644828236710837198748469019894783191134960775265774656985849542111380831356334592361931175454591373044887030885291746196665382040076381219847710365173234785936670443857288163736460810867524905086415908207617440338046395532398922451435990092537884040198395482706153874918085403813324997198323489329621313995180371720138804946918056519885206579943317649862114935305405940097634124431444433009578413590262081261586741356292260741422758194259868366345989411261397831248177035953552643445782280614382476297102512101606521900834243429082145272167282057616365726505082538666086413019850651983725847779124730715658724680762719441165499127838472819730916993745327425344917129417497422174867178849345801518423058426824962863396358899104839374781033730153021524104131289491014526530794338503987057050630051143093899078913947066886236366391078954694423950068782075125442764251852612823028166716085316326473103084997012345301078157463246084607480314098705354693379396683191651331976631672752658743647445454315092507781938804246029042232593678659469295623327204510705989191793070455824631847919636006234771303216335661450503597810167156608513457756080248118332921901587475543648716933806988654031585632162361187331800338212400666849524029936576305380224398476873034030906921598399651218952142869653648594500971526626446939337325801149662213373076716755988935246977935537667192929322343615896904454679542857320997646583636191080078169756252604444436773669278509800036550906222374894426126005936888480072052755144500827150214121849721748617242053611255930935970752245003060856020337367738015212273867746741836961003416962945157802801139536210636950955486751929799289622213398591042499859376328411380291040913923602254592084471189287 j.val
  caps := ![cap_relativeHlawka330Band0Box0160_0,cap_relativeHlawka330Band0Box0160_1,cap_relativeHlawka330Band0Box0160_2,cap_relativeHlawka330Band0Box0160_3,cap_relativeHlawka330Band0Box0160_4,cap_relativeHlawka330Band0Box0160_5,cap_relativeHlawka330Band0Box0160_6,cap_relativeHlawka330Band0Box0160_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0160_0 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3641184383182386138956835118924508727037181264087600668783909853148104829620913140158343497629053228120494663921986700001191918812170930839874870431875953737348840663737963824923292875642788750811838436063099824701950247100870963326840274603483267 (-524224584327935661/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_1 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3641184018525347100564995444597327037301679178235935985462002638237146116938104772323802661262313212159153508690328908691806504463449636301477005372985226643151085050176529886783456235232244337392167017272769697038652224570238742857418746648899713 (-1048449091856427687/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_2 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3641593085582645417592357336234716399179721883890072865592168369551987134288798361684288872346695215991286272557973246270049824062494062354116376848104768835123824493496134413692263896859037580074014493663522752224065164351194059582027156668493953 (-20971336844641461/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_3 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3629385201408747881521077963483647979593800081568918515009029437159170630342907822988812721677206155625660909177235049519856524451141683739673522208623990006601840844909250964728939752792166245342228044439917679740581130351482836327567280481476737 (-104505168110815803/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_4 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3641455219174858937274036846070879443952237652105513590047590743381639813155256495899975795655064621827851787712265276922881468861571860088317257784243763912335956584339715528638515469663617983346269536671597926949985069195361267198200647008149635 (-1048527158881076667/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_5 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3641455062893271158293412298605278568894635989105700942420283633370722374705533294354265480624460155509956985972566634884317964554510073892179849029511240169707197502331835419385642082602952742137753852886570599735349424357405160330064545790931073 (-419410848488373453/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_6 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3629791715866771625778136441277166691983988864400248388194486546223477710764349848356771973380828309194605295017985739995971249735297951582588940429633770794077659702383215921497556826411442368300918626337062952668897762821817628855478550587891841 (-1045168742062007013/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_7 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3641250724716606828520587398786935322961039936500418951444728863610184670850872216288217888841551530458721273381310188626774658897850743074606061136327183702808558007400472791680447675436457807130250791477326462477481508938469522037068936392093824 (-2096936522961452949/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_8 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3640015110385876319047988905437267357452902193013601297772524223199305579189424543641673536173177449466451942405445492986341322149683537896190185756990923979141027094414457561871525869280609081227503774159575755078045203618927303832263247944220800 (-2096225006397995499/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_9 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3641273333453043581984763239527386576990567497701262959120223719788971384282037077069441899279719153270964318084749498314357799249985693624885852404576046797345726233251169156739335434414931360509374651238397692096201912981532137982368672949371141 (-2096949587930774589/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_10 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3640287378959575640622295139194676616780774238993666096489789054762762622536807768759418440596091309177052225588835506220135400154279732299711430100028896612367558024446560109527903584026455385459582457557598381258632839771632735096654411870667013 (-1048190874224383371/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_11 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3638022103384524039028879266014802420619975270082887925848118244354858518780420077111751466003840732921796686369925267457735751362437023931400442519832245886195547607653500729269903656586477179218898562451205300676855159982818290183647363931996421 (-523769302365881823/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_12 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3641141744355719403067803112767231534138875958100198081564912339147348577408826810626711444195685118044991806272300510656348084276993214603775824083241355182540216491313686350768518756296064694659603997864262732706638578963591813995357721067684099 (-1048436891748554433/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_13 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3641740485167315712243949078146051253556153487733082156597871318566770901070766228119719505042292255886913798053429608482476081058115032412451238596624671036198435070939665981121742779611916944797437143641737042328394568153631227980791178000150656 (-1048609285721535933/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_14 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3640255080764666553296456785097789531249695165204115972644405224670961997206562404880494151104734706741864012982979466551238815265831789892198194163292609833193305323808982394436318254543188487561088131313848367935411553651275527447378818620358917 (-2096363175747568761/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_15 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3640255106811597820719709663632940633319918058417888839329044487195103200504946697505248658187371266663670374436760440712497969228241940874576256827620872636497037823928230365555961118289602782963151628347892286925373083833059889177568578445148421 (-2096363168764972839/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_16 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3637882335550747238486534978986004307496602598927915661968283091603952704769645877688853635177225304501798209594268606504714551964811370745149392652936465531262078817036318833672182732327210473701620034613969968803560248883086178287228317790798085 (-1047498362022407529/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0160_17 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3641056232280004266699717731045907398824037223263001689860637053033864036808654905255334093002711008532423581904152674741395070857315447140210901202550742362840950589776390294180672357820707530215813717509540541531939277102040829048763781291868419 (-41936490900618279/10000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0160 : ChartTree 83 8 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0160_0)
            (.leaf leaf_relativeHlawka330Band0Box0160_1))
          (.leaf leaf_relativeHlawka330Band0Box0160_2))
        (.leaf leaf_relativeHlawka330Band0Box0160_3))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0160_4)
          (.leaf leaf_relativeHlawka330Band0Box0160_5))
        (.leaf leaf_relativeHlawka330Band0Box0160_6)))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0160_7)
            (.leaf leaf_relativeHlawka330Band0Box0160_8))
          (.split 2 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band0Box0160_9)
              (.leaf leaf_relativeHlawka330Band0Box0160_10))
            (.leaf leaf_relativeHlawka330Band0Box0160_11)))
        (.leaf leaf_relativeHlawka330Band0Box0160_12))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0160_13)
          (.split 2 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band0Box0160_14)
              (.leaf leaf_relativeHlawka330Band0Box0160_15))
            (.leaf leaf_relativeHlawka330Band0Box0160_16)))
        (.leaf leaf_relativeHlawka330Band0Box0160_17)))

private def supportIndex_relativeHlawka330Band0Box0160 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0160_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0160.support (supportIndex_relativeHlawka330Band0Box0160 0 (by decide) j)).witness).Valid supportGridRelative133d40n64 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0160_through83 : ∀ j : Fin 19, ((model_relativeHlawka330Band0Box0160.support (supportIndex_relativeHlawka330Band0Box0160 64 (by decide) j)).witness).Valid supportGridRelative133d40n64 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0160 : ∀ j, ((model_relativeHlawka330Band0Box0160.support j).witness).Valid supportGridRelative133d40n64 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0160 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0160_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0160 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0160_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0160_0_valid : leaf_relativeHlawka330Band0Box0160_0.Valid model_relativeHlawka330Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0160_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_1_valid : leaf_relativeHlawka330Band0Box0160_1.Valid model_relativeHlawka330Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0160_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_2_valid : leaf_relativeHlawka330Band0Box0160_2.Valid model_relativeHlawka330Band0Box0160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0160_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_3_valid : leaf_relativeHlawka330Band0Box0160_3.Valid model_relativeHlawka330Band0Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0160_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_4_valid : leaf_relativeHlawka330Band0Box0160_4.Valid model_relativeHlawka330Band0Box0160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0160_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_5_valid : leaf_relativeHlawka330Band0Box0160_5.Valid model_relativeHlawka330Band0Box0160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0160_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_6_valid : leaf_relativeHlawka330Band0Box0160_6.Valid model_relativeHlawka330Band0Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0160_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_7_valid : leaf_relativeHlawka330Band0Box0160_7.Valid model_relativeHlawka330Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0160_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_8_valid : leaf_relativeHlawka330Band0Box0160_8.Valid model_relativeHlawka330Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0160_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_9_valid : leaf_relativeHlawka330Band0Box0160_9.Valid model_relativeHlawka330Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0160_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_10_valid : leaf_relativeHlawka330Band0Box0160_10.Valid model_relativeHlawka330Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0160_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_11_valid : leaf_relativeHlawka330Band0Box0160_11.Valid model_relativeHlawka330Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0160_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_12_valid : leaf_relativeHlawka330Band0Box0160_12.Valid model_relativeHlawka330Band0Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0160_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_13_valid : leaf_relativeHlawka330Band0Box0160_13.Valid model_relativeHlawka330Band0Box0160 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0160_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_14_valid : leaf_relativeHlawka330Band0Box0160_14.Valid model_relativeHlawka330Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0160_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_15_valid : leaf_relativeHlawka330Band0Box0160_15.Valid model_relativeHlawka330Band0Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0160_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_16_valid : leaf_relativeHlawka330Band0Box0160_16.Valid model_relativeHlawka330Band0Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0160_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0160_17_valid : leaf_relativeHlawka330Band0Box0160_17.Valid model_relativeHlawka330Band0Box0160 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0160) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0160_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0160 : tree_relativeHlawka330Band0Box0160.Valid model_relativeHlawka330Band0Box0160 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0160_0_valid,leaf_relativeHlawka330Band0Box0160_1_valid⟩,leaf_relativeHlawka330Band0Box0160_2_valid⟩,leaf_relativeHlawka330Band0Box0160_3_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0160_4_valid,leaf_relativeHlawka330Band0Box0160_5_valid⟩,leaf_relativeHlawka330Band0Box0160_6_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0160_7_valid,leaf_relativeHlawka330Band0Box0160_8_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0160_9_valid,leaf_relativeHlawka330Band0Box0160_10_valid⟩,leaf_relativeHlawka330Band0Box0160_11_valid⟩⟩,leaf_relativeHlawka330Band0Box0160_12_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0160_13_valid,⟨⟨leaf_relativeHlawka330Band0Box0160_14_valid,leaf_relativeHlawka330Band0Box0160_15_valid⟩,leaf_relativeHlawka330Band0Box0160_16_valid⟩⟩,leaf_relativeHlawka330Band0Box0160_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0160 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0160.orders model_relativeHlawka330Band0Box0160.signs := by
    simpa only [model_relativeHlawka330Band0Box0160,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0160.orders model_relativeHlawka330Band0Box0160.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0160.orders model_relativeHlawka330Band0Box0160.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0160.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0160_0_valid
    · exact cap_relativeHlawka330Band0Box0160_1_valid
    · exact cap_relativeHlawka330Band0Box0160_2_valid
    · exact cap_relativeHlawka330Band0Box0160_3_valid
    · exact cap_relativeHlawka330Band0Box0160_4_valid
    · exact cap_relativeHlawka330Band0Box0160_5_valid
    · exact cap_relativeHlawka330Band0Box0160_6_valid
    · exact cap_relativeHlawka330Band0Box0160_7_valid
  have hExtra : model_relativeHlawka330Band0Box0160.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0160.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0160,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0160.signs i (model_relativeHlawka330Band0Box0160.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0160 p (33/10 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n64,support_relativeHlawka330Band0Box0160,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0160 valid_relativeHlawka330Band0Box0160
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(133/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0160 p ha hb X h he ht

#print axioms solution
