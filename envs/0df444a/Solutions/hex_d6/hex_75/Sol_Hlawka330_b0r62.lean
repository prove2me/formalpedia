-- Prove2me | solution 1 for Hlawka330.b0r62
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:34:39.793232+00:00
-- url     : https://prove2.me/submissions/6780af9b-f018-4ef4-8734-aa9415261656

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

def gridExponentsRelative267d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223838349296, 10223838349299), (10449154829856, 10449154829859), (10675936584281, 10675936584284),
  (10904171057878, 10904171057881), (11133845987178, 11133845987181), (11364949389037, 11364949389040), (11597469550306, 11597469550309),
  (11831395018019, 11831395018022), (12066714590068, 12066714590071), (12303417306333, 12303417306336), (12541492440254, 12541492440257),
  (12780929490788, 12780929490791), (13021718174758, 13021718174761), (13263848419553, 13263848419556), (13507310356167, 13507310356170),
  (13752094312547, 13752094312550), (13998190807244, 13998190807247), (14245590543344, 14245590543347), (14494284402666, 14494284402669),
  (14744263440204, 14744263440207), (14995518878811, 14995518878814), (15248042104108, 15248042104111), (15501824659604, 15501824659607),
  (15756858242010, 15756858242013), (16013134696757, 16013134696760), (16270646013682, 16270646013685), (16529384322894, 16529384322897),
  (16789341890797, 16789341890800), (17050511116271, 17050511116274), (17312884526999, 17312884527002), (17576454775935, 17576454775938),
  (17841214637903, 17841214637906), (18107157006327, 18107157006330), (18374274890073, 18374274890076), (18642561410418, 18642561410421),
  (18912009798121, 18912009798124), (19182613390598, 19182613390601), (19454365629205, 19454365629208), (19727260056606, 19727260056609),
  (20001290314240, 20001290314243), (20276450139874, 20276450139877), (20552733365236, 20552733365239), (20830133913731, 20830133913734),
  (21108645798234, 21108645798237), (21388263118950, 21388263118953), (21668980061358, 21668980061361), (21950790894202, 21950790894205),
  (22233689967567, 22233689967570), (22517671711002, 22517671711005), (22802730631709, 22802730631712), (23088861312786, 23088861312789),
  (23376058411532, 23376058411535), (23664316657790, 23664316657793), (23953630852354, 23953630852357), (24243995865422, 24243995865425),
  (24535406635087, 24535406635090), (24827858165882, 24827858165885), (25121345527368, 25121345527371), (25415863852753, 25415863852756),
  (25711408337566, 25711408337569), (26007974238360, 26007974238363), (26305556871450, 26305556871453), (26604151611697, 26604151611700),
  (26903753891316, 26903753891319)
]

def supportGridRelative267d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative267d80n64[i.val]!⟩

theorem supportGridValidRelative267d80n64 : supportGridRelative267d80n64.Valid (267/187:ℚ) (267/187:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (133/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1158931039239/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1597519321507/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6158931039239/5000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6158931039239/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(133/40:ℚ)) ⟨6158931039239, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2783076279997/2000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2783076279997/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(133/40:ℚ)) ⟨2783076279997, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (133/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(176732719/146300000:ℚ),(645793089/292600000:ℚ),(22401/31250:ℚ),(1158931039239/5000000000000:ℚ),(1597519321507/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0620_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(119493/50000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0620_0_valid : cap_relativeHlawka330Band0Box0620_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0620_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0620_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0620_1_valid : cap_relativeHlawka330Band0Box0620_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0620_1) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0620_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0620_2_valid : cap_relativeHlawka330Band0Box0620_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0620_2) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0620_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(238821/100000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0620_3_valid : cap_relativeHlawka330Band0Box0620_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0620_3) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0620_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(298231/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0620_4_valid : cap_relativeHlawka330Band0Box0620_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0620_4) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0620_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2488074228493/2500000000000:ℚ),(2147027/100000000:ℚ),(2147027/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0620_5_valid : cap_relativeHlawka330Band0Box0620_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0620_5) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0620_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0620_6_valid : cap_relativeHlawka330Band0Box0620_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0620_6) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0620_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(298231/25000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0620_7_valid : cap_relativeHlawka330Band0Box0620_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0620_7) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0620 : ChartReplay 64 120 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n64 (by decide) (267/187:ℚ) 24991052842749735796694569162733101353661471476508509675273323919171155577286393559634116735881523807007553679228316060417732328124676998013296388935276731504321870182561150399230856675679626938100491286026261098872029149394603395168580196174101151910246008253928348181077403979034808243874798837669869413496012712081760972276939995188797161378108029642990110319845261229251892118775338058550899915360542604661635305591588430134600313909089788162541754374449742408532017349528187926443009508475738490569841875465789499988433737775170504543299260115844944419555990244562104299025312661776285980227954893590043768452844503434505983247372259171028003080943122846228970906852075419947015104645872835910289957038141630078088982327503276804204440618194950116685767303065579767762839573619038357638880267899923639231430942156534090545331510102393831823461098363214188736002572036499722787523648725583198002089994546201988487510181402728150319960419135786326258481784555897632533339159324440545158491829165680069446788229232619446387840585370600851993455006181049072312760060545221474136464983769314233668500817779329132524693136218142931542056355633225272798469226617553503805606749902909428510220650103011677120919934780453834050957714250558124026484037534667124306588633637650365148557085052166104889296663388628498053651137166135554713494051967065759586465986894101636193214154060617077958839376730697780904968524335365880958386009831354845828879907608671738612445214795824532146696596795601875545570265249564305050659907179049049863620630090838655271321826934233018142031913974323057237204363832803238238941212740384917533674701310035615507184747255499764846460124724932579361523669750109372755339021281272638661935728509784392887259545647866805259784171242649084542329209608639562202096321346547142947821879358936918661318103047154445884256357946251877979082623939685535184885142381231791721074364285838522130169589302638526300664089938011764696507214456048943571821493638683115641411222854826013502985133384336376089756202603830518011206316347247230998521313428613559541604639142199248385404278529026274801928772537543749713180148134248347924103228367713635453155262947076598521360522370753227352241535568608081850877116037585880039217763587488843221033467678958178685990067685125712100573313635338641458979724479016125066075770158485100069409949579971909874796316164206050366152685837713281177730036927214710113966074030560789050845656281170617353755507712240513205483452580665161085050778581509192689818056654270387894030109786775264218152232201483995035343566099837418204179963797246552498979622537789303679390158134183675284693929717818025138615874219945780205305896174347207379978068961600382336744872464743755897892182968163760400630414141950236050118922394653811015510658708567802781894210348721613561711624709468361511857227073765706387643693559396914182567746893019819055044499995451159753095245784209572994705691820917989280182448626438218266492037650220147849831221818605823084322417313118066273724817654011366695406356701656404936528337173020570525759540535708006232618132989149046137657836699107 j.val
  caps := ![cap_relativeHlawka330Band0Box0620_0,cap_relativeHlawka330Band0Box0620_1,cap_relativeHlawka330Band0Box0620_2,cap_relativeHlawka330Band0Box0620_3,cap_relativeHlawka330Band0Box0620_4,cap_relativeHlawka330Band0Box0620_5,cap_relativeHlawka330Band0Box0620_6,cap_relativeHlawka330Band0Box0620_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0620_0 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3687058525242334660633158661651481783748161019156924456458053916517069834193897608608156004287194476509618197815246850302261878396387335135073082544760351482779258585222255952112984800518621175274546533514972418328023365892042085915038343935234304 (-310641202741897022047743/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_1 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3687027425206268883390192908556014959616881743914669230926250095469486814887383122536709935799780421315016105519754029824366484526041960181377410127519727154209281828387796247324497920591235920569273953662496595961324880876410380279804521225560195 (-621277167721964372827743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_2 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3686772686217387315012125791295366477051709951916592110419123395367572555241074780349185922142062238994628622969205951264164611659664549782190619610627559091327357291801781541334698445203843092585986717373347582920670187129889032569349923203649792 (-310617120582875219242743/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_3 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3686884375459138026493913526286534936868602152396727428456218129142908761450272795329595902954733327907917125030668753427347417516543277265792008021854795621133752048979318229461694003922042523846499205266777757107584639081628877548358948957995139 (-310626532050687167432577/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_4 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3686665633329422131233690837838073631267580586205364041238625169081823008241631079642543344493932788617649489667909577678194696330626863161047525135130194381998399890484829788252174524461034166586305291327363816155404550684033958698194513260839043 (-621216199708294988467743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_5 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3686459784430738005268616441495904461933189476419008915780420049663129629276974488401496689532319354646158359224349833618166056067708989619302602623230038105557925702466762431862000955109557065795561094051539765017985762803386303605494535453233283 (-6211815155522300823/1463000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_6 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3686554829683338283392028456855062335920420874358627441875383916658111671727404227954227538543654410234333968108411067203554471782247027895594661679658066091308374503742696458048090656212132727758783376756569070936970738981036214830198126038659203 (-155299381704620101532583/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_7 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3686581840351177150442515583456457342140548501663287676475464595929927490960063826658293992236432936152236605815776979413813319179916305783270904423446363226926288324949557789546029207128767306784244839355931571408787131445382123184554066091839619 (-621202093058160053932257/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_8 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3688306537912400599408189276657219131583932099348585447381221174713529204341636954875394787492236810873090010585905544905342476245362120617742083312124102735468874950743941600843377415599748097822601763242832069392830890427764832161792491933958275 (-31074635326346490987/7315000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_9 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3687072616632210327485277624008465594091328279743478941312821339203293759107735129350941082121452444994941137991024428819620951968031258759322407467922681061705350871442553416584316252503722548467245482852358031631349406705385679506461430466052225 (-31064238728120281407/7315000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_10 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3686815481325642427552755257561517443018609711123489655198055642430017859441728747542650109956839727842658945768511014566578824058924826928982506799701261680087796035319786512673282271257177293216572697934584098979204713708727992492917736502923393 (-970689760807078479/228593750000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_11 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3686480127084144534622959962537935906550350881362527851794024289839197981551143747366325493266797695484452377141203661031524284367868288260670800317895103714123948808099644165091467253716693759180061496652313644260531587932564269816425587590819969 (-621184956791948781902589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_12 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3687299250982133776207170472831352219432127881315101940073138612455917882750218466315852626593878982017030373355781802887696068979927569765661473029091479684846246512849672986446058214987075822980005113866070786118615369019361928789019733355860229 (-155330743157100915021309/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_13 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3687207409502093435201241509303498671419934470523504040490178048822354626454656982321716584059804274577178949572807003260959408223938098769973698017721204490485368651771525189513037936334981756095402429188957165484729808002928795221037449357758725 (-621307499775938466242979/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_14 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3687416618454925155962883582526066629686319662256046252414899706859501739938836404060589423522177579357346087274593427657520414827064944079322007448364425377456655242111963727549183880970081787920745738960486175729791240175503780003382683837337861 (-621342759077820623282589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_15 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3688324197731875101763974003063042278076156171447311924385013121924820155632455496666379581130326327970906427376245586448196230039340397555635293756910448412996674740857449615746272046179635538621691322246983721384047690015661042088095057203798145 (-62149567467288545691/14630000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_16 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3687492180602854194083322406663614651068647472514949290974846604759955737279043515766079060676942236882703723133541915448696867896843117017975663588347549889587232111189941300520707531094520911205631346847866584828673191371531348838666045643493637 (-24854219098052975250087/5852000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_17 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3687407736451325169556116468873282866464733376340344483636024651653117320196102020753409648837916301398588357318717169545113452359594644055061868715714044643297709371883138901934679372597226229135318811899229555719580488937573560297626485579256069 (-310670626045153979657589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0620_18 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 3687133879014811888312464979886313539160545512257782500497386861999688649978657317759451746565901470597102540095238954937589254991022584553934160848113219148276817397757112203150449209295134226859619662794062491749942577912418106167132624000323846 (-621295114337368576082589/146300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0620 : ChartTree 120 8 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0620_0)
              (.leaf leaf_relativeHlawka330Band0Box0620_1))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0620_2)
              (.leaf leaf_relativeHlawka330Band0Box0620_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0620_4)
            (.leaf leaf_relativeHlawka330Band0Box0620_5)))
        (.split 2 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0620_6)
            (.leaf leaf_relativeHlawka330Band0Box0620_7))
          (.leaf leaf_relativeHlawka330Band0Box0620_8)))
      (.split 1 false
        (.split 0 false
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0620_9)
              (.leaf leaf_relativeHlawka330Band0Box0620_10))
            (.leaf leaf_relativeHlawka330Band0Box0620_11))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0620_12)
              (.leaf leaf_relativeHlawka330Band0Box0620_13))
            (.leaf leaf_relativeHlawka330Band0Box0620_14)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band0Box0620_15)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0620_16)
            (.leaf leaf_relativeHlawka330Band0Box0620_17)))))
    (.leaf leaf_relativeHlawka330Band0Box0620_18)

private def supportIndex_relativeHlawka330Band0Box0620 {n : ℕ} (start : ℕ) (h : start+n≤120)
    (j : Fin n) : Fin 120 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0620_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0620.support (supportIndex_relativeHlawka330Band0Box0620 0 (by decide) j)).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0620_through120 : ∀ j : Fin 56, ((model_relativeHlawka330Band0Box0620.support (supportIndex_relativeHlawka330Band0Box0620 64 (by decide) j)).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0620 : ∀ j, ((model_relativeHlawka330Band0Box0620.support j).witness).Valid supportGridRelative267d80n64 (267/187:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0620 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0620_through64 a
    rwa [hEq] at hValid
  by_cases ht120 : j.val<120
  · let a : Fin 56 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0620 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0620_through120 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0620_0_valid : leaf_relativeHlawka330Band0Box0620_0.Valid model_relativeHlawka330Band0Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0620_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_1_valid : leaf_relativeHlawka330Band0Box0620_1.Valid model_relativeHlawka330Band0Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0620_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_2_valid : leaf_relativeHlawka330Band0Box0620_2.Valid model_relativeHlawka330Band0Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0620_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_3_valid : leaf_relativeHlawka330Band0Box0620_3.Valid model_relativeHlawka330Band0Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0620_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_4_valid : leaf_relativeHlawka330Band0Box0620_4.Valid model_relativeHlawka330Band0Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0620_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_5_valid : leaf_relativeHlawka330Band0Box0620_5.Valid model_relativeHlawka330Band0Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0620_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_6_valid : leaf_relativeHlawka330Band0Box0620_6.Valid model_relativeHlawka330Band0Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0620_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_7_valid : leaf_relativeHlawka330Band0Box0620_7.Valid model_relativeHlawka330Band0Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0620_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_8_valid : leaf_relativeHlawka330Band0Box0620_8.Valid model_relativeHlawka330Band0Box0620 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0620_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_9_valid : leaf_relativeHlawka330Band0Box0620_9.Valid model_relativeHlawka330Band0Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0620_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_10_valid : leaf_relativeHlawka330Band0Box0620_10.Valid model_relativeHlawka330Band0Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0620_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_11_valid : leaf_relativeHlawka330Band0Box0620_11.Valid model_relativeHlawka330Band0Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0620_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_12_valid : leaf_relativeHlawka330Band0Box0620_12.Valid model_relativeHlawka330Band0Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0620_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_13_valid : leaf_relativeHlawka330Band0Box0620_13.Valid model_relativeHlawka330Band0Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0620_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_14_valid : leaf_relativeHlawka330Band0Box0620_14.Valid model_relativeHlawka330Band0Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0620_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_15_valid : leaf_relativeHlawka330Band0Box0620_15.Valid model_relativeHlawka330Band0Box0620 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0620_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_16_valid : leaf_relativeHlawka330Band0Box0620_16.Valid model_relativeHlawka330Band0Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0620_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_17_valid : leaf_relativeHlawka330Band0Box0620_17.Valid model_relativeHlawka330Band0Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0620_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0620_18_valid : leaf_relativeHlawka330Band0Box0620_18.Valid model_relativeHlawka330Band0Box0620 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0620) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band0Box0620_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0620 : tree_relativeHlawka330Band0Box0620.Valid model_relativeHlawka330Band0Box0620 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0620_0_valid,leaf_relativeHlawka330Band0Box0620_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0620_2_valid,leaf_relativeHlawka330Band0Box0620_3_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0620_4_valid,leaf_relativeHlawka330Band0Box0620_5_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0620_6_valid,leaf_relativeHlawka330Band0Box0620_7_valid⟩,leaf_relativeHlawka330Band0Box0620_8_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0620_9_valid,leaf_relativeHlawka330Band0Box0620_10_valid⟩,leaf_relativeHlawka330Band0Box0620_11_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0620_12_valid,leaf_relativeHlawka330Band0Box0620_13_valid⟩,leaf_relativeHlawka330Band0Box0620_14_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0620_15_valid,⟨leaf_relativeHlawka330Band0Box0620_16_valid,leaf_relativeHlawka330Band0Box0620_17_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0620_18_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0620 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0620.orders model_relativeHlawka330Band0Box0620.signs := by
    simpa only [model_relativeHlawka330Band0Box0620,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0620.orders model_relativeHlawka330Band0Box0620.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0620.orders model_relativeHlawka330Band0Box0620.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0620.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0620_0_valid
    · exact cap_relativeHlawka330Band0Box0620_1_valid
    · exact cap_relativeHlawka330Band0Box0620_2_valid
    · exact cap_relativeHlawka330Band0Box0620_3_valid
    · exact cap_relativeHlawka330Band0Box0620_4_valid
    · exact cap_relativeHlawka330Band0Box0620_5_valid
    · exact cap_relativeHlawka330Band0Box0620_6_valid
    · exact cap_relativeHlawka330Band0Box0620_7_valid
  have hExtra : model_relativeHlawka330Band0Box0620.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0620.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0620,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0620.signs i (model_relativeHlawka330Band0Box0620.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0620 p (133/40 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n64,support_relativeHlawka330Band0Box0620,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0620 valid_relativeHlawka330Band0Box0620
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(267/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0620 p ha hb X h he ht

#print axioms solution
