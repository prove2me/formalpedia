-- Prove2me | solution 1 for Hlawka330.b1r88
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:41:25.822019+00:00
-- url     : https://prove2.me/submissions/c413fb7d-8315-44db-82e5-dd9912c4eb42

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

def gridExponentsRelative17d5n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridRelative17d5n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative17d5n128[i.val]!⟩

theorem supportGridValidRelative17d5n128 : supportGridRelative17d5n128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1087/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (565912065949/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (310957468259/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3065912065949/2500000000000 : ℝ) ^ (1087/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3065912065949/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(1087/320:ℚ)) ⟨3065912065949, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13818435605091/10000000000000 : ℝ) ^ (1087/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13818435605091/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1087/320:ℚ)) ⟨13818435605091, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1087/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(561655861/455181250:ℚ),(19615324317/9103625000:ℚ),(720403/1000000:ℚ),(565912065949/2500000000000:ℚ),(310957468259/2000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0880_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001501/10000000000000:ℚ),(201463/100000000:ℚ),(201463/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0880_0_valid : cap_relativeHlawka330Band1Box0880_0.Valid (1087/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0880_0) (p:=(1087/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1069611869/1250000000000:ℚ)⟩,⟨(1069611869/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1069611869/1250000000000:ℚ),(1069611869/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0880_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978586814001/10000000000000:ℚ),(957259/50000000:ℚ),(100671/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0880_1_valid : cap_relativeHlawka330Band1Box0880_1.Valid (1087/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0880_1) (p:=(1087/320:ℚ)) (caps:=![⟨(1069611869/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1069611869/1250000000000:ℚ),(1069611869/1250000000000:ℚ)⟩,⟨(90131680173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90131680173/10000000000000:ℚ),(1069611869/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0880_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000010543/10000000000000:ℚ),(105799/10000000:ℚ),(201463/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0880_2_valid : cap_relativeHlawka330Band1Box0880_2.Valid (1087/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0880_2) (p:=(1087/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1069611869/1250000000000:ℚ)⟩,⟨(90131680173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90131680173/10000000000000:ℚ),(1069611869/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0880_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978586814001/10000000000000:ℚ),(211471/20000000:ℚ),(957259/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0880_3_valid : cap_relativeHlawka330Band1Box0880_3.Valid (1087/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0880_3) (p:=(1087/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1069611869/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90131680173/10000000000000:ℚ)⟩,⟨(90131680173/10000000000000:ℚ),(1069611869/1250000000000:ℚ)⟩,⟨(90131680173/10000000000000:ℚ),(90131680173/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0880_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010543/10000000000000:ℚ),(105799/10000000:ℚ),(105799/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0880_4_valid : cap_relativeHlawka330Band1Box0880_4.Valid (1087/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0880_4) (p:=(1087/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90131680173/10000000000000:ℚ)⟩,⟨(90131680173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90131680173/10000000000000:ℚ),(90131680173/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0880_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010543/10000000000000:ℚ),(201463/100000000:ℚ),(105799/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0880_5_valid : cap_relativeHlawka330Band1Box0880_5.Valid (1087/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0880_5) (p:=(1087/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90131680173/10000000000000:ℚ)⟩,⟨(1069611869/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1069611869/1250000000000:ℚ),(90131680173/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0880_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9978586814001/10000000000000:ℚ),(957259/50000000:ℚ),(211471/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0880_6_valid : cap_relativeHlawka330Band1Box0880_6.Valid (1087/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0880_6) (p:=(1087/320:ℚ)) (caps:=![⟨(1069611869/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1069611869/1250000000000:ℚ),(90131680173/10000000000000:ℚ)⟩,⟨(90131680173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90131680173/10000000000000:ℚ),(90131680173/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0880 : ChartReplay 128 68 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 142885335097874027755911238258320315316643808639902995540440732557867314107700325133441696619442036119356814131514969749232218548107295671255685333922978079497995779993617873013947464313500214296369518721139838902692594438825543249985376686590336504362969368317585721994604037678156735136919712684384336091319172754098415058279419938507950712976942259969616441710442360082055985093145015819217542320263311821395676001099974958656524342025341158602344633075422345161897752490157606796241732719888314293832212770307902878935791434538975003865850862862222950705469811071790516755131075469816849086706133930945002456236492165742309104359632138476645907740961800634519748176028079874953750962715212331485292365556534697329661317899498470969023489322673266081678591031702646042216917813870137146355661708579178905713148552891814222361555590990755853023967646345838115472252030514486523600426948286564525741622689812753082010955675645356634974889626891949202978054229678433953860499162382310863926798833172432775629687708565557901914099696256740565306345011520574389026509779348748361996240368223139070729727828932560781285788328958164937271191877231832411300954479032979940384108499078988191566097603326722829751690303342299673856572335091113625184904401064635266290963472980087989380439529036833215211370564397763588458319542282789213168054691516919317784639813554694928621681128133100388380254787237154613262260624479048145935299377121110876794690490745048917205505478558753645296315125604491561427904730977462631079818781734347845886364554129073962769920236818035923329396356628548112579669475948944937916351406865332463825470910042407239406423558619727828282414015074537039921261174613131696552650852225843639079712975517062782555750059622536278007238664922287460 j.val
  caps := ![cap_relativeHlawka330Band1Box0880_0,cap_relativeHlawka330Band1Box0880_1,cap_relativeHlawka330Band1Box0880_2,cap_relativeHlawka330Band1Box0880_3,cap_relativeHlawka330Band1Box0880_4,cap_relativeHlawka330Band1Box0880_5,cap_relativeHlawka330Band1Box0880_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0880_0 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3823157518499716812040822200937707346299833351603472396041589265722584390657875954264306898569335118790331677455005062160848426091863824474532533531336868734719531949141751240219957247838161807434732189313709340400494689506917948056497731647893760 (-32069429421605874117682221/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0880_1 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3819233756663006307220983347023597473566705690691703004115010992086075327122013209250174465844732896795544617047822697492260258378332466555028214450747791279670241955764144705118165902940348613341593451188998774472853229261158123489284791445811456 (-16018258313774083503701157/3641450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0880_2 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3823147646712724334008385070427672290101920180203835253755089229674806329405151344923157898270314270887739682816550839210324466106377167290697427290139257233610025872619263967459385657139075358580396341803103438020476220143790240321179580392861952 (-32069346772190453853427407/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0880_3 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3821998977038935491561704068905435349335192242085240346466534816257378412026862951979697244494456156620980509652405911567412318123358589652389798717019724076198480114531557514389601426600400450871802547538181564647961496372472201436873840483438720 (-32059711933212004939057407/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0880_4 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3821331654657019744798213788565395775577548148896196197201338720690734325262005944697702395322191907437617276438003188000570110742826857246289720541657760952878792863339474333614320508635521966105507543735966375382434461622866014668151548534833280 (-16027057153659959656946157/3641450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0880_5 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3820204161138441309168692908117607148338276076620089210992210169921488889895718449910009514041917982305631481734965424179005293002008739962229829310484745047292233672431754911586713716816298519171289039291487372170487884602386407003801404245340417 (-32044656510844674960854907/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0880_6 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3823227167994223153351365154149950602509161662749350325744498433449132552256748560242831624346532618194242004538531790577422644870707792113030001309870165293539223629410581132483039121176345916775143697226054346025511922723496556608539269371064578 (-32070015144371015587905909/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0880_7 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3822356340937447780500212856977983318452310354584532496691046096000600265941659217913691373962003199795962399316084429386189900152087204852046739917485546886462644819971742296831379145524099522987190913086614522604108052581901468235333862198931714 (-2003919349129891737289713/455181250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0880_8 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3822959379492721243676089376306482674269283506024685366917191939047893446622986986254448306221741387910961805095932310151070670468236496744919208026703870083461217907878071870473695092921333773575361143452497527781336314653965199879496353742545026 (-32067768027824521107330501/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0880_9 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3820745650794868171937401542797056011128948520289756503421230190825892086177486434462873570859560347758636449033900172132444603977246718029372313379688761953125727024205446129587419880621637966179923501488499784315466622498179845971263722992926850 (-2003074920333405045724713/455181250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0880_10 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3817925445346799375963890147910332664338947583384043697204622420548835148391249713912365614184283974457473457389774736997898685414590406039930464043221927893416767598153755635147081657813211872851288119592487652624540235573233415967769441864212610 (-1000798189934322520535169/227590625000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0880 : ChartTree 68 7 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0880_0)
              (.leaf leaf_relativeHlawka330Band1Box0880_1))
            (.leaf leaf_relativeHlawka330Band1Box0880_2))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0880_3)
              (.leaf leaf_relativeHlawka330Band1Box0880_4))
            (.leaf leaf_relativeHlawka330Band1Box0880_5)))
        (.leaf leaf_relativeHlawka330Band1Box0880_6))
      (.leaf leaf_relativeHlawka330Band1Box0880_7))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band1Box0880_8)
        (.leaf leaf_relativeHlawka330Band1Box0880_9))
      (.leaf leaf_relativeHlawka330Band1Box0880_10))

private def supportIndex_relativeHlawka330Band1Box0880 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0880_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0880.support (supportIndex_relativeHlawka330Band1Box0880 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0880_through68 : ∀ j : Fin 4, ((model_relativeHlawka330Band1Box0880.support (supportIndex_relativeHlawka330Band1Box0880 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0880 : ∀ j, ((model_relativeHlawka330Band1Box0880.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0880 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0880_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0880 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0880_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0880_0_valid : leaf_relativeHlawka330Band1Box0880_0.Valid model_relativeHlawka330Band1Box0880 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0880_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0880_1_valid : leaf_relativeHlawka330Band1Box0880_1.Valid model_relativeHlawka330Band1Box0880 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0880_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0880_2_valid : leaf_relativeHlawka330Band1Box0880_2.Valid model_relativeHlawka330Band1Box0880 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0880_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0880_3_valid : leaf_relativeHlawka330Band1Box0880_3.Valid model_relativeHlawka330Band1Box0880 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0880_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0880_4_valid : leaf_relativeHlawka330Band1Box0880_4.Valid model_relativeHlawka330Band1Box0880 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0880_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0880_5_valid : leaf_relativeHlawka330Band1Box0880_5.Valid model_relativeHlawka330Band1Box0880 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0880_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0880_6_valid : leaf_relativeHlawka330Band1Box0880_6.Valid model_relativeHlawka330Band1Box0880 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0880_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0880_7_valid : leaf_relativeHlawka330Band1Box0880_7.Valid model_relativeHlawka330Band1Box0880 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0880_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0880_8_valid : leaf_relativeHlawka330Band1Box0880_8.Valid model_relativeHlawka330Band1Box0880 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0880_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0880_9_valid : leaf_relativeHlawka330Band1Box0880_9.Valid model_relativeHlawka330Band1Box0880 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0880_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0880_10_valid : leaf_relativeHlawka330Band1Box0880_10.Valid model_relativeHlawka330Band1Box0880 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0880) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0880_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0880 : tree_relativeHlawka330Band1Box0880.Valid model_relativeHlawka330Band1Box0880 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0880_0_valid,leaf_relativeHlawka330Band1Box0880_1_valid⟩,leaf_relativeHlawka330Band1Box0880_2_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0880_3_valid,leaf_relativeHlawka330Band1Box0880_4_valid⟩,leaf_relativeHlawka330Band1Box0880_5_valid⟩⟩,leaf_relativeHlawka330Band1Box0880_6_valid⟩,leaf_relativeHlawka330Band1Box0880_7_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0880_8_valid,leaf_relativeHlawka330Band1Box0880_9_valid⟩,leaf_relativeHlawka330Band1Box0880_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0880 (p : ℝ) (hpa : (1087/320 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (561655861/455181250 : ℝ) (19615324317/9103625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0880.orders model_relativeHlawka330Band1Box0880.signs := by
    simpa only [model_relativeHlawka330Band1Box0880,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0880.orders model_relativeHlawka330Band1Box0880.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0880.orders model_relativeHlawka330Band1Box0880.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0880.caps j).Valid (1087/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0880_0_valid
    · exact cap_relativeHlawka330Band1Box0880_1_valid
    · exact cap_relativeHlawka330Band1Box0880_2_valid
    · exact cap_relativeHlawka330Band1Box0880_3_valid
    · exact cap_relativeHlawka330Band1Box0880_4_valid
    · exact cap_relativeHlawka330Band1Box0880_5_valid
    · exact cap_relativeHlawka330Band1Box0880_6_valid
  have hExtra : model_relativeHlawka330Band1Box0880.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0880.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0880,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0880.signs i (model_relativeHlawka330Band1Box0880.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0880 p (1087/320 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0880,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0880 valid_relativeHlawka330Band1Box0880
private def cap_relativeHlawka330Band1Box0881_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978586814001/10000000000000:ℚ),(100671/50000000:ℚ),(957259/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0881_1_valid : cap_relativeHlawka330Band1Box0881_1.Valid (1087/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0881_1) (p:=(1087/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1069611869/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90131680173/10000000000000:ℚ)⟩,⟨(1069611869/1250000000000:ℚ),(1069611869/1250000000000:ℚ)⟩,⟨(1069611869/1250000000000:ℚ),(90131680173/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0881 : ChartReplay 128 59 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 1464363211140517405827949379440398817076360360817838121538430064379159230374703871983860368060917052964910536394897443213644245425065596120253737166698910305369450259003996793013943642549834664952602018732022298175426320824616771730443307961245626223256760831385100883494875733420156651054644566921754937041841261362477505491751590940559421377854317642655218107423508760077830736622187793880995717504658113715399840067016247331324317927997602637919331086047819573387649514707597798039854915420971285549748853445385534413442610778788768258758853701815002972203675911756958629913125295319868749735866823926353305399493486340137694952783946668832803866398102716020420415893102199592846707559103009657390323641027367523275423478789633785367871407271363308799646863364113144487424598234441239681093265180571945842555647315066491357187907554955130194317852662396485265458758580422511109046650902408639872131920258537532874118747750585186630773875787197810749946461898920071539599708713468233647106259369614615488424723424566180494648274625336335207084521708006609257243874032366415138787817182938641812803433791473187627221719970784964810157718894623507263882882916260261999289027124714713174442066154820591429505202074489392051110779784378263627596083970465386150749025987910526714404908844908618860225055316768313984001832923717660907025010999463028111847415866266026563097920009815830248450317230140935189040458933092599382411439257220513520731860050765316786355109005807126476751991661146079951479893619050476789371031441684922793 j.val
  caps := ![cap_relativeHlawka330Band1Box0880_0,cap_relativeHlawka330Band1Box0881_1,cap_relativeHlawka330Band1Box0880_1,cap_relativeHlawka330Band1Box0880_5,cap_relativeHlawka330Band1Box0880_2,cap_relativeHlawka330Band1Box0880_6,cap_relativeHlawka330Band1Box0880_3,cap_relativeHlawka330Band1Box0880_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0881_0 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3822954352434965252991016170792142966747245232643065785037797688411346265248530669534595081001059000614351312707788273265049828366768994795403720154090160929194675988380435840466423563347047083716107852797758752313743821260236717983526462530842880 (-32067726466438300283227407/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0881_1 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3817708239986034722363835277110634538550977032598043426093757941104678237764045554894577088618127767999068203897732079286264130453865849923578421901298262646227005126434350646534873754634013402369202866595584254417537062300182780497902451567685888 (-32023720320001840433309721/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0881_2 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3822879441460320688510708139932454315878906582516729648458520801346375031888472339596096565311799852904488766827156236384230408921779876922522498611394286673415614538393482785720215182152314672565778360898109375901428604477141775800514133451665664 (-32067097559409524669287407/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0881_3 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3821430007869905530936375440834599520126468800859886146790397736027500883517022552029743987334014031513756453808680299299993185182031937689597929545208673900738532203413731902818996684225889246341789506294521243015708048780467564333438683160588418 (-32054939124931706366595909/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0881_4 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3822132493609181975114905202321515823082926102635443958798297786588817633396619385577512982123556266155228742659523778611158947686748056542894641995240958144571148354968221309759549526888852087192469009154395150775032754947411928288835857363562755 (-32060832332969720126670501/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0881_5 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3822764887056118664018356343182572312702223020265393832848216509393249804992344449480045758472914280697002618372506794341958528136254227418266764808907566079992629372180332452761941054197226405714651406612693985032467025882053898452104420327952512 (-32066136474585672780727407/7282900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0881_6 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3821573578555663475330593341433520162886995544886633761000225411864066991466154234477233068207640896475219016114926685957040655877713146718415743454405573980371316457977420892754934583541830884774397784985886957930226130875998202960903678143582336 (-2003508973392296058379713/455181250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0881_7 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3818073834714862283801402936164490018507474674390111027888736393298925492918339229914460167899797275055643529982341927501946907475557008857385235512598620555394367575323627350676096637382412272491203392245089903172357242378940641839739772009242752 (-1000837087999572374375169/227590625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0881_8 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3823209221658503066302239034087711356548241308589950109936814356587602288898423292848131445235381570312172550414463414593814965275102602509648987924632122099212021025563780671298820062095419051987223177117870594367008106535159008685442522262860039 (-16034932131408413307562203/3641450000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0881 : ChartTree 59 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band1Box0881_0)
              (.leaf leaf_relativeHlawka330Band1Box0881_1))
            (.leaf leaf_relativeHlawka330Band1Box0881_2))
          (.leaf leaf_relativeHlawka330Band1Box0881_3))
        (.leaf leaf_relativeHlawka330Band1Box0881_4))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0881_5)
          (.leaf leaf_relativeHlawka330Band1Box0881_6))
        (.leaf leaf_relativeHlawka330Band1Box0881_7)))
    (.leaf leaf_relativeHlawka330Band1Box0881_8)

private theorem support_relativeHlawka330Band1Box0881 : ∀ j, ((model_relativeHlawka330Band1Box0881.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0881_0_valid : leaf_relativeHlawka330Band1Box0881_0.Valid model_relativeHlawka330Band1Box0881 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0881) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0881_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0881_1_valid : leaf_relativeHlawka330Band1Box0881_1.Valid model_relativeHlawka330Band1Box0881 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0881) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0881_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0881_2_valid : leaf_relativeHlawka330Band1Box0881_2.Valid model_relativeHlawka330Band1Box0881 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0881) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0881_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0881_3_valid : leaf_relativeHlawka330Band1Box0881_3.Valid model_relativeHlawka330Band1Box0881 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0881) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0881_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0881_4_valid : leaf_relativeHlawka330Band1Box0881_4.Valid model_relativeHlawka330Band1Box0881 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0881) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0881_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0881_5_valid : leaf_relativeHlawka330Band1Box0881_5.Valid model_relativeHlawka330Band1Box0881 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0881) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0881_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0881_6_valid : leaf_relativeHlawka330Band1Box0881_6.Valid model_relativeHlawka330Band1Box0881 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0881) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0881_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0881_7_valid : leaf_relativeHlawka330Band1Box0881_7.Valid model_relativeHlawka330Band1Box0881 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0881) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0881_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0881_8_valid : leaf_relativeHlawka330Band1Box0881_8.Valid model_relativeHlawka330Band1Box0881 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0881) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band1Box0881_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0881 : tree_relativeHlawka330Band1Box0881.Valid model_relativeHlawka330Band1Box0881 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0881_0_valid,leaf_relativeHlawka330Band1Box0881_1_valid⟩,leaf_relativeHlawka330Band1Box0881_2_valid⟩,leaf_relativeHlawka330Band1Box0881_3_valid⟩,leaf_relativeHlawka330Band1Box0881_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0881_5_valid,leaf_relativeHlawka330Band1Box0881_6_valid⟩,leaf_relativeHlawka330Band1Box0881_7_valid⟩⟩,leaf_relativeHlawka330Band1Box0881_8_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0881 (p : ℝ) (hpa : (1087/320 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (561655861/455181250 : ℝ) (19615324317/9103625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0881.orders model_relativeHlawka330Band1Box0881.signs := by
    simpa only [model_relativeHlawka330Band1Box0881,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0881.orders model_relativeHlawka330Band1Box0881.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0881.orders model_relativeHlawka330Band1Box0881.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0881.caps j).Valid (1087/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0880_0_valid
    · exact cap_relativeHlawka330Band1Box0881_1_valid
    · exact cap_relativeHlawka330Band1Box0880_1_valid
    · exact cap_relativeHlawka330Band1Box0880_5_valid
    · exact cap_relativeHlawka330Band1Box0880_2_valid
    · exact cap_relativeHlawka330Band1Box0880_6_valid
    · exact cap_relativeHlawka330Band1Box0880_3_valid
    · exact cap_relativeHlawka330Band1Box0880_4_valid
  have hExtra : model_relativeHlawka330Band1Box0881.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0881.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0881,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0881.signs i (model_relativeHlawka330Band1Box0881.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0881 p (1087/320 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0881,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0881 valid_relativeHlawka330Band1Box0881
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1087/320 : ℝ)≤p) (hb : p≤(17/5 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (561655861/455181250 : ℝ) (19615324317/9103625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0880 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0881 p ha hb X h he ht

#print axioms solution
