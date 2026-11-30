-- Prove2me | solution 1 for Hlawka320.b1r56p44
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:21:58.24967+00:00
-- url     : https://prove2.me/submissions/9b9536aa-3cb4-4355-b224-f7f8ef912102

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

def gridExponentsRelative105d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225510581177, 10225510581180), (10452547179315, 10452547179318), (10681096764152, 10681096764155),
  (10911146610172, 10911146610175), (11142684285086, 11142684285089), (11375697638903, 11375697638906), (11610174793574, 11610174793577),
  (11846104133139, 11846104133142), (12083474294382, 12083474294385), (12322274157926, 12322274157929), (12562492839772, 12562492839775),
  (12804119683231, 12804119683234), (13047144251240, 13047144251243), (13291556319035, 13291556319038), (13537345867158, 13537345867161),
  (13784503074780, 13784503074783), (14033018313319, 14033018313322), (14282882140352, 14282882140355), (14534085293774, 14534085293777),
  (14786618686222, 14786618686225), (15040473399731, 15040473399734), (15295640680615, 15295640680618), (15552111934560, 15552111934563),
  (15809878721921, 15809878721924), (16068932753206, 16068932753209), (16329265884744, 16329265884747), (16590870114523, 16590870114526),
  (16853737578194, 16853737578197), (17117860545228, 17117860545231), (17383231415220, 17383231415223), (17649842714336, 17649842714339),
  (17917687091890, 17917687091893), (18186757317050, 18186757317053), (18457046275668, 18457046275671), (18728546967221, 18728546967224),
  (19001252501863, 19001252501866), (19275156097588, 19275156097591), (19550251077482, 19550251077485), (19826530867085, 19826530867088),
  (20103988991830, 20103988991833), (20382619074585, 20382619074588), (20662414833262, 20662414833265), (20943370078525, 20943370078528),
  (21225478711556, 21225478711559), (21508734721908, 21508734721911), (21793132185425, 21793132185428), (22078665262223, 22078665262226),
  (22365328194748, 22365328194751), (22653115305883, 22653115305886), (22942020997127, 22942020997130), (23232039746817, 23232039746820),
  (23523166108422, 23523166108425), (23815394708874, 23815394708877), (24108720246959, 24108720246962), (24403137491754, 24403137491757),
  (24698641281112, 24698641281115), (24995226520189, 24995226520192), (25292888180018, 25292888180021), (25591621296121, 25591621296124),
  (25891420967167, 25891420967170), (26192282353663, 26192282353666), (26494200676685, 26494200676688), (26797171216643, 26797171216646),
  (27101189312085, 27101189312088)
]

def supportGridRelative105d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative105d32n64[i.val]!⟩

theorem supportGridValidRelative105d32n64 : supportGridRelative105d32n64.Valid (105/73:ℚ) (105/73:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560440_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560440_0_valid : cap_relativeHlawka320Band1BoxCap560440_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560440_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560440_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(53801/20000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560440_1_valid : cap_relativeHlawka320Band1BoxCap560440_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560440_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560440_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560440_2_valid : cap_relativeHlawka320Band1BoxCap560440_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560440_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560440_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(2328131/100000000:ℚ),(53801/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560440_3_valid : cap_relativeHlawka320Band1BoxCap560440_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560440_3) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560440_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560440_4_valid : cap_relativeHlawka320Band1BoxCap560440_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560440_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560440_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(648841/50000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560440_5_valid : cap_relativeHlawka320Band1BoxCap560440_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560440_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560440_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974284350339/5000000000000:ℚ),(58159/2500000:ℚ),(58159/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560440_6_valid : cap_relativeHlawka320Band1BoxCap560440_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560440_6) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560440_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(2328131/100000000:ℚ),(648841/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560440_7_valid : cap_relativeHlawka320Band1BoxCap560440_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560440_7) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560440 : ChartReplay 64 134 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative105d32n64 (by decide) (105/73:ℚ) 3304916685849602185470540616571790439147887566398569298647255916099341602047106453071736425034753775424187758119638897225406409693052258535488363446061424593759360176789615226056986335492924989422505606066066014630840338245289258215601414863914313347873250070034445370629205938479553606964657172870104012382193737048221364539184329173261572057964681222192275329073855345397078460734872193627409926540035930233608685392800989104136380609114692548549953055780016862265008467278274566486110918795340686904054468291801390167114675206045752184444229450160880226929060210787339287227364204738785462353290772941129239685990550049682225014603943973378805618554575686317389526394485464915758817210592854066164498052588270191709041964896824640369651319618970793239322445073721128726582755783183713054877549094952135247220767330820271708079797410545161497344663055430570368241335321939216543338638679370110675514628914499451872196002480723563078004320708021237470560159039836673308155238033023324296932157289401026791179498775734497419447964404585073688549824551172635835935350457109025641928536225997946342984515644083671834603790658561261793732185474222903026707206825579530131593822394534641054172516118882785461340682724656256339163322071724872707171846218505240116992607010229827819218201597000506846686228868053278936846528554244532427159790266545458111967551181505497787213174523265553650240977151683255234650277730655424704851289557248436571128400256263561273537190892215299811134778637656554314390597033452657522620426202758447854141633142078845570857547299766954121491413881757860634932614730954489657148383342246360327830886738068365323353114015872253479956957494541995120773168118908104729729735361856752587889841924787335145005705311593483370525778007282814098353111664589696682481269450328913467517633934262700265851877314065414891758380879220673933837109905494959034199298755018053428937076436763739867974036547448894561929890539972762736803764459899061232671322233531426392302077482089942651784936475965743923030296567617796182570172576809113800739965786733218348081347287914308280731779135891330079750181237316115819491483134671597272062891731354639024111824204930967793773750482082792807738409309932469764940164469759530172672356529536368938691380389221212951615249565672395893838283858971081226273489954154848081552999841094228997080271423815092281875330262766641672920308971242042589312745623142999008161128376965998648991816577169958654339162491246781065115513327068136702905229269639624563249890658128147568360843663779360283533330769185125277842333713893142849085693851486465356512148477564543445961399854534355802148739505700109788913171622229576742247592211717050952423385412133972833888560322875269807249075507682221172130326723931507921603469180012293324828267398340851690467997220747121536116580329664314613012031396950894227512424813486866604873468164787985657542866352989941106981831500754418768769297809735271934441578087762236785395485494931794848266853779595153289477967990294268728641963231792233799324893862736226865905299485944050404398239398549962431704157712149692483805792442182123003118334798255535077825081247230015709233418470950381724905749397859232295411927382797048466979554655774166544264254938471986868535106081069405812632908276494063261598890707697210790374287102301781506077080149522483662422301111905244357516728109210366337700175918357811928454453080388139689863844130113511030795856992568306472805256492457943658728700652470024 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560440_0,cap_relativeHlawka320Band1BoxCap560440_1,cap_relativeHlawka320Band1BoxCap560440_2,cap_relativeHlawka320Band1BoxCap560440_3,cap_relativeHlawka320Band1BoxCap560440_4,cap_relativeHlawka320Band1BoxCap560440_5,cap_relativeHlawka320Band1BoxCap560440_6,cap_relativeHlawka320Band1BoxCap560440_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560440_0 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3592191850403948648098920651928729094967987763141622890472403025272759181821431488636235932169746179665181452700465267026810587313738413492095716778714870037817299783357100177467509614815639549398470109989916865459846377126330484672860381141233920 (-3522969483284793098543187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_1 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3592044216396895313819802545439340581550790884133751819901322669813764287142938145872363291420069806583544560394099396553072200009692466622929979370856564902589433275662518056297447489225675741482863329057130446974657888538758431834850269006848129 (-3522824680348291159223973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_2 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3594018704030038333371060161058461565196800843931424487451308849844038655421112300790368198396272173816642076072132035474861594583522306172658836255478619265315187763113581790321043873124935320061608452912587567792688079954113671849414528991731841 (-88119028076634996337929/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_3 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3592086099862552260006940525624920588017986328185889291137995110522087699227246516591310600958045458204981938627500102048242712471029072272745435904281485035998832557227838142111901751792658507485666967263285759063150102428198895044708461938700544 (-1761432891894143125868187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_4 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3592044502913140340136540733568533907179260412716204156423191789071603906596500428933929089464020870285432994562662905656906083860441957465526960330236233215761297359196914283514616059433792332361513053454208803065745201524538024305782627610665089 (-3522824944726498902204759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_5 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3591984464736313502492214232484476851346672012000771392356931703645144662564253615290421711566985610091102053779680524668684880961392075965206003450470563946864841298542938519759864534154632926291872409566291892250385632242971331749670493128192256 (-3522766124290994839523973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_6 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3591984021938480040821842895972510637029752188575128327872102136886789559341322514817430361926575467814056755217850135961056210992688133071213553847364752117215642985807988663220179771559638425151439196827755051940262041526785888887540004594192513 (-880691407010912661802893/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_7 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3574984101470372058298159512803600441079199544699864640961828895994806422414271415256597130479235807670604668240701889030699698216957751457019515742467502775677779878465795277720562710339916343443135856627599845459427322488612621074737852837441665 (-1753046681438506007543187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_8 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3593451141395302167503746096559762073416234964881518746822185626442611251235319520417205811715630888350058826293491844470548361765388624360532730663574683400890302853314855315489862627807841567507087730547208243057251836219661601980399412013846657 (-881051119408107172095579/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_9 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3574385048095600156680491292779191438634850623537768221802856011174664111600163459893089002727399779356891050433008490616964223858024836270488012618353753454672851178382717365763997372170906315774181828669304771428754194367319987048430391482921089 (-3505505829214372204585071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_10 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3593995235744866193408705188505270544714931508377212819294016445176489505434038672250452741617824608057599317575719079095687670888707781430163223930429189730709435552328453993876411811642157450558065554594107068439137990396001420845419007134380160 (-70494762106715373417/17030000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_11 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3594020371033645881012239940732445094873845261061739008977316696285770623398833605687251552852691113787343818569704024970229243842364205320999913663687899288197260819456612820777300819926858388342841076262644622376082547592039629990195093429956736 (-3524762743923099614454759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_12 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3592252149050089300111836995264613840855993197089299557082541256818107632216881618115102783652321133296204634345833434687567403078921525185616067760702021391580409923862245680279030146134883891990525228256643222278048309786910288195231154875101446 (-88075718153788055587929/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_13 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3592253086739618883851736401602071767806429544445806173355066134228225019932889910320823139499184089295259531660981090829430011840446548701661083105457705006153178217740561299715345853510674880968783918390024903934922701849182319277740446381207814 (-3523029582764209684854759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_14 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3592360868941663288813191387512872536896523561040011150039530117331810457227355816414645781030362296828821798752908200682788720710853306591058892587592152412085797540337697678072492128711291847454930759145568881002710090101968454713141769630609670 (-3523135254525199933554759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_15 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3592442786540848439651761406138302627343276864589260529671975347884579339916554070770433287827727940785287234861715602030867420596897624174822543137322004837832552915385597991844400048424113118997794222980515560421090741634589760305457243311796486 (-1761607797910966546515393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_16 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3589782092500540738546153177059108562545637284701202354757333651852471227789290478519393617507917149515673943274014948596667892703884201765028007581884336069909990100126967857790283247417507126247182071144045582547231773781057692816102919244574983 (-3520606169588947884835071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_17 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3594033863344099977694038321265345027939996010156434595622570956039276773585997467369216765447654578861177087099354397153569314653659657578408071843273936257218699921602165206596502424637035153165044282563972444176213796556875389555095187959279879 (-3524776060273186691635071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560440_18 : ReplayLeaf 134 8 := (decodeReplayLeaf 16 3585957204815343458554411872941066771933713631640777769994220234027300288687864784271263111049328653728358151869284493047128889099959184130429313846608048324399920123689596849635574657461430769430327218003945771979292221270519635962889988750405895 (-1758427473051352889318913/425750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560440 : ChartTree 134 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560440_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560440_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560440_2))
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560440_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560440_4))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560440_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560440_6))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560440_7))
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560440_8)
        (.leaf leaf_relativeHlawka320Band1BoxCap560440_9)))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560440_10)
            (.leaf leaf_relativeHlawka320Band1BoxCap560440_11))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560440_12)
              (.leaf leaf_relativeHlawka320Band1BoxCap560440_13))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560440_14)
              (.leaf leaf_relativeHlawka320Band1BoxCap560440_15))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560440_16))
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560440_17)
        (.leaf leaf_relativeHlawka320Band1BoxCap560440_18)))

private def supportIndex_relativeHlawka320Band1BoxCap560440 {n : ℕ} (start : ℕ) (h : start+n≤134)
    (j : Fin n) : Fin 134 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560440_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560440.support (supportIndex_relativeHlawka320Band1BoxCap560440 0 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560440_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560440.support (supportIndex_relativeHlawka320Band1BoxCap560440 64 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560440_through134 : ∀ j : Fin 6, ((model_relativeHlawka320Band1BoxCap560440.support (supportIndex_relativeHlawka320Band1BoxCap560440 128 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560440 : ∀ j, ((model_relativeHlawka320Band1BoxCap560440.support j).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560440 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560440_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560440 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560440_through128 a
    rwa [hEq] at hValid
  by_cases ht134 : j.val<134
  · let a : Fin 6 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560440 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560440_through134 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560440_0_valid : leaf_relativeHlawka320Band1BoxCap560440_0.Valid model_relativeHlawka320Band1BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560440_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_1_valid : leaf_relativeHlawka320Band1BoxCap560440_1.Valid model_relativeHlawka320Band1BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560440_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_2_valid : leaf_relativeHlawka320Band1BoxCap560440_2.Valid model_relativeHlawka320Band1BoxCap560440 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560440_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_3_valid : leaf_relativeHlawka320Band1BoxCap560440_3.Valid model_relativeHlawka320Band1BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560440_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_4_valid : leaf_relativeHlawka320Band1BoxCap560440_4.Valid model_relativeHlawka320Band1BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560440_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_5_valid : leaf_relativeHlawka320Band1BoxCap560440_5.Valid model_relativeHlawka320Band1BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560440_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_6_valid : leaf_relativeHlawka320Band1BoxCap560440_6.Valid model_relativeHlawka320Band1BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560440_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_7_valid : leaf_relativeHlawka320Band1BoxCap560440_7.Valid model_relativeHlawka320Band1BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560440_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_8_valid : leaf_relativeHlawka320Band1BoxCap560440_8.Valid model_relativeHlawka320Band1BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560440_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_9_valid : leaf_relativeHlawka320Band1BoxCap560440_9.Valid model_relativeHlawka320Band1BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560440_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_10_valid : leaf_relativeHlawka320Band1BoxCap560440_10.Valid model_relativeHlawka320Band1BoxCap560440 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560440_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_11_valid : leaf_relativeHlawka320Band1BoxCap560440_11.Valid model_relativeHlawka320Band1BoxCap560440 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560440_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_12_valid : leaf_relativeHlawka320Band1BoxCap560440_12.Valid model_relativeHlawka320Band1BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560440_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_13_valid : leaf_relativeHlawka320Band1BoxCap560440_13.Valid model_relativeHlawka320Band1BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560440_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_14_valid : leaf_relativeHlawka320Band1BoxCap560440_14.Valid model_relativeHlawka320Band1BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560440_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_15_valid : leaf_relativeHlawka320Band1BoxCap560440_15.Valid model_relativeHlawka320Band1BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560440_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_16_valid : leaf_relativeHlawka320Band1BoxCap560440_16.Valid model_relativeHlawka320Band1BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560440_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_17_valid : leaf_relativeHlawka320Band1BoxCap560440_17.Valid model_relativeHlawka320Band1BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560440_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560440_18_valid : leaf_relativeHlawka320Band1BoxCap560440_18.Valid model_relativeHlawka320Band1BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560440_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560440 : tree_relativeHlawka320Band1BoxCap560440.Valid model_relativeHlawka320Band1BoxCap560440 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560440_0_valid,leaf_relativeHlawka320Band1BoxCap560440_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560440_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560440_3_valid,leaf_relativeHlawka320Band1BoxCap560440_4_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560440_5_valid,leaf_relativeHlawka320Band1BoxCap560440_6_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560440_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560440_8_valid,leaf_relativeHlawka320Band1BoxCap560440_9_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560440_10_valid,leaf_relativeHlawka320Band1BoxCap560440_11_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560440_12_valid,leaf_relativeHlawka320Band1BoxCap560440_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560440_14_valid,leaf_relativeHlawka320Band1BoxCap560440_15_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560440_16_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560440_17_valid,leaf_relativeHlawka320Band1BoxCap560440_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560440 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560440.orders model_relativeHlawka320Band1BoxCap560440.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560440,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560440.orders model_relativeHlawka320Band1BoxCap560440.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560440.orders model_relativeHlawka320Band1BoxCap560440.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560440.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560440_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560440.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560440.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560440,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560440.signs i (model_relativeHlawka320Band1BoxCap560440.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560440 p (131/40 : ℝ) (105/32:ℚ) (105/73:ℚ) supportGridRelative105d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative105d32n64,support_relativeHlawka320Band1BoxCap560440,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560440 valid_relativeHlawka320Band1BoxCap560440
private def cap_relativeHlawka320Band1BoxCap560441_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560441_6_valid : cap_relativeHlawka320Band1BoxCap560441_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560441_6) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560441 : ChartReplay 64 88 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative105d32n64 (by decide) (105/73:ℚ) 8706696336333362632485670508395202923074405523950598647986978599573316615647477445907324267262432452161297789482140852705387468421938267259850752909615357578714425959404142508686761474329669231829046090070075218725602243080366100837326274633518648483427969951280692918360834245597210513642958586871865022873703165473412064137853854729337723459711398919402003867740785247114874765712044614804626839785628725207495058682087953215532794341321957971500956285902885345129348460785674020732247930524891041765748247137461395131547476243863201361796749703271992244104245675222918918011616958379652152419617660818421122557862403078272968902410369802971858987439120562904073404803112071489289317646452850613933203408648757055280238589853716720184981826767701625765893769199571604309206272552876174126819478983400977036712803690147993154338708743176863543052339496335262382793298584612317415924265702151451906520455083220819349655862185931034220425846689251751403803676588337765583626717808986365461422330516908699836157387777237877092007188382348613282816882327068477043960792218932731031745670795534381045932868217754560693503735349281491427258787242839935597127139354166337061293800077500483557963173425507866980703482732115885343957520841539160796614882885168997582152049424226961970752748414226075718144732086447873816352805051041363513132944417990155397527516105658297732620191254798445504472011626192194372483425369700740119257219326928072417858112243089859041083467990776697760297205927989734696482608013327434585862428385239217047184550908094351839938709192125780351752402335173841252365763970019851047192598698016565094316029972032617955357160886975664262373113906004757276469766311989278127522122557319068894753144525889136235126438596205597518802448615293849624153226301327149182611405131949417139011524360300630148293062207085968135108107677257976283649307754889159569152131883863400363651097265663640169403322446948115929582355830469172751559590315259981916746366105285301932548612785783433408234267706612728882136447900359799983385965376903623963606637141349904622077721057735508014703646081771156879996422588172725996896946426906637161429452010375696552688901528801653526785936614673949969966141195755003609357551654406841316696521517065867732967490649179495200218868725639 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560440_0,cap_relativeHlawka320Band1BoxCap560440_2,cap_relativeHlawka320Band1BoxCap560440_3,cap_relativeHlawka320Band1BoxCap560440_4,cap_relativeHlawka320Band1BoxCap560440_1,cap_relativeHlawka320Band1BoxCap560440_5,cap_relativeHlawka320Band1BoxCap560441_6,cap_relativeHlawka320Band1BoxCap560440_7,cap_relativeHlawka320Band1BoxCap560440_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560441_0 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3593362894391791817270801789587248972869433576127761496651357480849157181077310935745125025268060706321202527986760608887427208439597167065590709866870062947086539140825658019762329095239887598733280423571803528264222408363217581129359760621793536 (-3524117951864235917593187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_1 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3592260952912895125491473463388436279216505499023776877150018878686887032457552089269028226302314669670517647515286732539400522183518232192185298101876835665787832985201731846501392784140458414506517997678399385035619264979831712037188941288501376 (-3523037285713640824173973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_2 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3591267210386945532450667562665422172904801616813344091677179421554914156218153436413282650282466878413660502323880005924835880337891002739918993374591733066015503445870077111544636183654265209245677689537851558015875992497189764526646541547172099 (-88051567866551696066679/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_3 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3580609274911653987213457211465057775262000430595919358210111649369643148204945972304041044722639434234523118875387389055742878847496088191481732293004794588782593664977135684411550283284107688690618826661301644663718522160893773232706168290226306 (-3511610099740584070989129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_4 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3594029226990315199149388248169445785911574466017506909490912329668785541380533149853898450905342240188439806519394086344978313880624639800483575857358693102863660946536519839836992889784353390411676727866046913888535590547581407351351511840682246 (-1762385729569138604543187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_5 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3593049836323554144339616270649063340926544501923033802297661284104066452048356857509162827049955172526427962803000694575458982534920234848521595725062796458522752473062230405247246355007520057182703920288690848317577540416284716652517798772961536 (-88095272438810303066679/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_6 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3591810158671529304420589890100670043254523663692737000607556339506262978632554104352584577770898963240805237077446738119183349495366375350066380988980391110033191463310659360965413685793940707014431275882195923259733850614355410882144435423916160 (-3522595128199228673604759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_7 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3592695233399768135780891364225391978655990164516333037754542786306492395471440069835041037183107030292726775444928199163094109301152906664305811394483204812454395119584308567485750212568267562354698997358533372704039087273576084357513070686990595 (-880865800749332992127893/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_8 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3593339634482070363211887436501210311747732144101344910596141978683806748766182441099671341101495963873272766868263774431843310135569871488681413218649168581688279628859301933602172153305643026222577573087520913642697656559109772870967740376772867 (-88102378004902892089179/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_9 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3591780751686002922689364615840792940193529471021008396183353957627033844270092841145064648040503882556774994674295196607510836038883378037769129065236747098891470345033608738374731646186533907143710716240001769921178125122367363867277877576429827 (-3522566298629948422254759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_10 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3592469640927099772724265107652820967578311168266833169878698626448194586474715784228071864059500127793502717022729013834159163543884065176048487504935085024115015491668268934630682514374419480693118720645945003964599917275503579416224593723461762 (-3523241930392348647535071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_11 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3593517847586562075089815003413084505985416093016823991831477816758147140763537023952783629284002424223211457447513888995538876072307929014642011032330959463971621579778252143740846513050785486233694761752603014192913255115992167061375597811560704 (-704853988286585202100551/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_12 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3591850244898919995775326309838432914204140634741885958648502069728164839568702711352123402176430317610595509599667698219001731272083734774390096475613364555684799205500888104551391887803772822101780687597624990977022662238043895623185701272506496 (-440329305063369977228341/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_13 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3593969735799046598457536161689854924979737277540315018718533374309151156972223390129646264667124854834975702875501926901136937975720314743156686347423218116218373137495344235523725950515576037271698855665010893017723792915117035404638566553972995 (-440589141639083810284591/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560441_14 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3593847263127704756906821251749796785954069509861774255968333470428346780171385149813503292364555797777560778747929857488798051501710373471343028618030498873686434483103086086669997073622183338525070970356727819932097284575463369983303187796541570 (-881148256737340474897971/212875000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560441 : ChartTree 88 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560441_0)
            (.leaf leaf_relativeHlawka320Band1BoxCap560441_1))
          (.leaf leaf_relativeHlawka320Band1BoxCap560441_2))
        (.leaf leaf_relativeHlawka320Band1BoxCap560441_3))
      (.leaf leaf_relativeHlawka320Band1BoxCap560441_4))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560441_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560441_6))
            (.leaf leaf_relativeHlawka320Band1BoxCap560441_7))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560441_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560441_9)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560441_10))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560441_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560441_12))
          (.leaf leaf_relativeHlawka320Band1BoxCap560441_13))
        (.leaf leaf_relativeHlawka320Band1BoxCap560441_14)))

private def supportIndex_relativeHlawka320Band1BoxCap560441 {n : ℕ} (start : ℕ) (h : start+n≤88)
    (j : Fin n) : Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560441_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560441.support (supportIndex_relativeHlawka320Band1BoxCap560441 0 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560441_through88 : ∀ j : Fin 24, ((model_relativeHlawka320Band1BoxCap560441.support (supportIndex_relativeHlawka320Band1BoxCap560441 64 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560441 : ∀ j, ((model_relativeHlawka320Band1BoxCap560441.support j).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560441 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560441_through64 a
    rwa [hEq] at hValid
  by_cases ht88 : j.val<88
  · let a : Fin 24 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560441 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560441_through88 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560441_0_valid : leaf_relativeHlawka320Band1BoxCap560441_0.Valid model_relativeHlawka320Band1BoxCap560441 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560441_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_1_valid : leaf_relativeHlawka320Band1BoxCap560441_1.Valid model_relativeHlawka320Band1BoxCap560441 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560441_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_2_valid : leaf_relativeHlawka320Band1BoxCap560441_2.Valid model_relativeHlawka320Band1BoxCap560441 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560441_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_3_valid : leaf_relativeHlawka320Band1BoxCap560441_3.Valid model_relativeHlawka320Band1BoxCap560441 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560441_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_4_valid : leaf_relativeHlawka320Band1BoxCap560441_4.Valid model_relativeHlawka320Band1BoxCap560441 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560441_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_5_valid : leaf_relativeHlawka320Band1BoxCap560441_5.Valid model_relativeHlawka320Band1BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560441_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_6_valid : leaf_relativeHlawka320Band1BoxCap560441_6.Valid model_relativeHlawka320Band1BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560441_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_7_valid : leaf_relativeHlawka320Band1BoxCap560441_7.Valid model_relativeHlawka320Band1BoxCap560441 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560441_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_8_valid : leaf_relativeHlawka320Band1BoxCap560441_8.Valid model_relativeHlawka320Band1BoxCap560441 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560441_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_9_valid : leaf_relativeHlawka320Band1BoxCap560441_9.Valid model_relativeHlawka320Band1BoxCap560441 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560441_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_10_valid : leaf_relativeHlawka320Band1BoxCap560441_10.Valid model_relativeHlawka320Band1BoxCap560441 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560441_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_11_valid : leaf_relativeHlawka320Band1BoxCap560441_11.Valid model_relativeHlawka320Band1BoxCap560441 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560441_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_12_valid : leaf_relativeHlawka320Band1BoxCap560441_12.Valid model_relativeHlawka320Band1BoxCap560441 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560441_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_13_valid : leaf_relativeHlawka320Band1BoxCap560441_13.Valid model_relativeHlawka320Band1BoxCap560441 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560441_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560441_14_valid : leaf_relativeHlawka320Band1BoxCap560441_14.Valid model_relativeHlawka320Band1BoxCap560441 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560441) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560441_14 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560441 : tree_relativeHlawka320Band1BoxCap560441.Valid model_relativeHlawka320Band1BoxCap560441 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560441_0_valid,leaf_relativeHlawka320Band1BoxCap560441_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560441_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560441_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560441_4_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560441_5_valid,leaf_relativeHlawka320Band1BoxCap560441_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560441_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560441_8_valid,leaf_relativeHlawka320Band1BoxCap560441_9_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560441_10_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560441_11_valid,leaf_relativeHlawka320Band1BoxCap560441_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560441_13_valid⟩,leaf_relativeHlawka320Band1BoxCap560441_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560441 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560441.orders model_relativeHlawka320Band1BoxCap560441.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560441,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560441.orders model_relativeHlawka320Band1BoxCap560441.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560441.orders model_relativeHlawka320Band1BoxCap560441.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560441.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560440_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560441_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_6_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560441.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560441.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560441,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560441.signs i (model_relativeHlawka320Band1BoxCap560441.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560441 p (131/40 : ℝ) (105/32:ℚ) (105/73:ℚ) supportGridRelative105d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative105d32n64,support_relativeHlawka320Band1BoxCap560441,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560441 valid_relativeHlawka320Band1BoxCap560441
private def model_relativeHlawka320Band1BoxCap560442 : ChartReplay 64 114 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative105d32n64 (by decide) (105/73:ℚ) 110435077106016581095531488451064591891279559353559186288677842188027713113995852692814171265754656773072257163215254020865930820922353882192261064259773322374918467747836646403113482615475998761840572103857828751353007305967957252847454532335906937964518440487987912144812849726254929147093133913651233173515670642376252043546816877622551087040454729453546930782265685348224040619855574332373033051381524565954283903046778396994275588038077816345302245149647107160196662435561815495254213598884559843341745707012177609855989228139805929572061991935709966126439720250908919078261007485931719812072386940812298541649781540641274644027582573420772475116587390114075480422262814797542685146919990014409504911860159586405194978818163439650781973550395214680468361276714333958730506841253341660435634797059554637806560383556005494167649161715998403507637403841573667649250851319912453239011113389589569754645935662313455464044680737052684840126537571089569709130369854954480527237370731522064535173042874205221796016523183476162981854676558538099253033294178456749446594213405070645289414144464714766949129903815264693818188395034825788454382305805455567470478794585166601108733164887353007580045226815350534155656556932537669354059563651326218035726101429611466056200076715211771430978702088171381756102167348516710194757494385551229527196297779564104163971286697824138557118223310648625549608137890014830188987070902594817157661272544402859878003570489965555279575064788334668581117491390951849726344272469786423446710638159409343121096572392505991926897122760140660107849308725104275997463543053295997001560975746560869275946878048930154514012412398378979664452428946745492388700674700554018104606738613577947319998983366290378111196626843989934232358978158303986825389445637606770631627874369173216181183164101429440831678784197914999530885473826513367075891665919854264768549234912270791449196775925384708260363805969534065947018402092671893493785754777565537501452508683318130648422868548020297723628094247469951183486929524473691464420990934115006127010622829472297945170715872743081848443864061860129033283248606968634983684623515559011480965918192153443759670798608951292813670388652675609529223848154253967272622346694803031697378418073622466232806589563250446033434239739626851665623449857780025730357229172982339676734780824474052852970375884714920395827436760305828250104440727614484916187113550847758033643081062987779922225949421124203208199501359935699567127807328270485432505995494268617152775082952173974192849813355699427327346568054044809578629705761294725379447014825666239305063888807432634316805727993802720393322296013504577486080753744746026692856090697511265232548102237181150652290218316353575239484999941960132769168060690250910735351670899642890766013872053406862473394973254741331181861198035189258777035635549943916282683925390755912160169838583446762081852825009496071534251674578930019872337032436887491393320618537573201985 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560440_0,cap_relativeHlawka320Band1BoxCap560440_1,cap_relativeHlawka320Band1BoxCap560440_3,cap_relativeHlawka320Band1BoxCap560440_2,cap_relativeHlawka320Band1BoxCap560440_4,cap_relativeHlawka320Band1BoxCap560440_6,cap_relativeHlawka320Band1BoxCap560440_5,cap_relativeHlawka320Band1BoxCap560441_6,cap_relativeHlawka320Band1BoxCap560440_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560442_0 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592370923057175060868395982708690854748997492482785213508959988131940846881505796583332677464613405065621488901383315322745970886301923580233625215365936341913531256731189886705450302043611242905700446660171318235303192104154883448323358107332864 (-3523145116135460608493187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_1 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592313854230524727063797744761959796675144526974704760108693505403988582333865536511333855043465810261709626348241475782808476812044960402831376555968676941251061254165721839287417914926014970385290707488111384364172213509178790560788541124342016 (-88077226929188415169179/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_2 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3594024147838695756626335767295996793025132968614564695622307820979405371474393656664824610666173283222967095764471100027210986618805744343992676089221853296959331113164778469301060638112469043977436314696127881952579915187297309423828488059461760 (-3524766479559214312623973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_3 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592144471035771311426405081961691671117264907948097977045576444673685560970941204013828430125023716620834185633191306276602945720314057999595738864025677569146942658889045241207383519056041758623218929196753724012691417137191513973272205807284480 (-88073074696046615374179/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_4 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592138141631446290350074668847974807715309000400521454662236455150104409568304180784204363723922664814479857186065819266100694260392965942913002803413242557192775668240976915103166236535823556701523623958785501123290196409155407425407380487893248 (-3522916874974772520504759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_5 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3593899409084325002018217191051421549693506641351877992106099601770191443634653432494626552625105766314968461712519034670085009386894225377401848348943390712137950310901610314717237824907563550849422414157830599985087266312708769848432791426658562 (-3524644164080364506154759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_6 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592324689753978826014930018762715236664105744133240329980913608308289730888096424880339092734121529994443583763519069604095015915091037043777530856428435551185518656115560530542156336737724497507087448350102902289681134905344391800957300506325248 (-3523099720668383237023973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_7 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592010485620760144067543123938667098841525933205293241824422794532992794613039764513969174303062196104190212439591935330598977111750666880864164454193618371880070227828808253068937442115657268940517080472723277432038499172328333482257845798232192 (-3522791634271593611023973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_8 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3593966662261144233707687342057143626687622700937576827184665609231323476057275630941424632252276380515695557040751865452082947974602455808337864813665883247185778180332977844526951636930690086348201197824697910370112497834273325003256369680969988 (-3524710076013389251104759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_9 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592579558977516600930089084047029195145969141123818268929397472920729822132276931441675642806597766550883763940959456997955026145439397558244904100495727296112124115360126636728623219800747642088913925875509321934806379842217465590506000648728832 (-3523349712285617909993187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_10 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592454820223145569610761970737351277350876758431348833284033442435755166573540736693104693306769441165638828535944627647693864943826598220074055447950209948671170618952701259411325331260784673872145394134605719142993882202962907655572169708761346 (-3523227327740368085304759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_11 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592554085078628086632247389397763498345546956616949412975215323372591560714965486126083753317975392089757887095539155939168895957027712647964244254020196375275433108964212902701218294906220007994153952918952883069345694942911321257474784234270976 (-3523324751178181559154759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_12 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592454195096791996054864205535232479333246130845418425778024314472192457918474887098103036997338288703820454751766773743692755862166141577260071946120453710915299378640740309472813683193977087845100120413437691609585884335362751588630763580125442 (-1761613357073108932621179/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_13 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3590522502571904609576500258093665878483888051980669508589484865259160641168789063329183483653296853618118707241002090745711857524659808361238147898721243418646190413396252517103198792942388110319780180384516034868238780200292286217583037742755970 (-3521332326000814573839129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_14 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3593763756665706209972027533465302275394650858117612424922027052307106275210959601495740859697890702423088328047030128145952264277878032919223664028038903651566960348988284788000698008053661119659185699738937292843683027194562553507020901882491143 (-3524511132995332469443187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_15 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3591123665748118804400998587388290730902903860793374912604338657871375636672965520271708977510892392110784636505432607639690621186748384226490013635818511162635693029233104819107605252140892096296906792544030675021558517111022344642505549221163268 (-704384380046817852043983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_16 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3592394860187111805071797874300502295541790362324941239828414244312304462891271533918139790896435719071614192494068436863602620684679719840512146399412595883401892631593466717600071811970564009722670180230272398408314538584246330241802941168840964 (-440396071739443060740841/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560442_17 : ReplayLeaf 114 9 := (decodeReplayLeaf 16 3590164253077725227210986835036894744058041485681360259756087599060839053909382905052265018144198766595181916442914525180693087314420237203297321007771804033186887938710491961885129040821676390766478583985168581490662066057506157307060523198533762 (-1760490471185484200318913/425750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560442 : ChartTree 114 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560442_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560442_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560442_2))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560442_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560442_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560442_5)))
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560442_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560442_7))
            (.leaf leaf_relativeHlawka320Band1BoxCap560442_8))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560442_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560442_10))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560442_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560442_12)))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560442_13))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560442_14)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560442_15)
          (.leaf leaf_relativeHlawka320Band1BoxCap560442_16))
        (.leaf leaf_relativeHlawka320Band1BoxCap560442_17)))

private def supportIndex_relativeHlawka320Band1BoxCap560442 {n : ℕ} (start : ℕ) (h : start+n≤114)
    (j : Fin n) : Fin 114 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560442_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560442.support (supportIndex_relativeHlawka320Band1BoxCap560442 0 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560442_through114 : ∀ j : Fin 50, ((model_relativeHlawka320Band1BoxCap560442.support (supportIndex_relativeHlawka320Band1BoxCap560442 64 (by decide) j)).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560442 : ∀ j, ((model_relativeHlawka320Band1BoxCap560442.support j).witness).Valid supportGridRelative105d32n64 (105/73:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560442 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560442_through64 a
    rwa [hEq] at hValid
  by_cases ht114 : j.val<114
  · let a : Fin 50 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560442 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560442_through114 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560442_0_valid : leaf_relativeHlawka320Band1BoxCap560442_0.Valid model_relativeHlawka320Band1BoxCap560442 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560442_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_1_valid : leaf_relativeHlawka320Band1BoxCap560442_1.Valid model_relativeHlawka320Band1BoxCap560442 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560442_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_2_valid : leaf_relativeHlawka320Band1BoxCap560442_2.Valid model_relativeHlawka320Band1BoxCap560442 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560442_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_3_valid : leaf_relativeHlawka320Band1BoxCap560442_3.Valid model_relativeHlawka320Band1BoxCap560442 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560442_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_4_valid : leaf_relativeHlawka320Band1BoxCap560442_4.Valid model_relativeHlawka320Band1BoxCap560442 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560442_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_5_valid : leaf_relativeHlawka320Band1BoxCap560442_5.Valid model_relativeHlawka320Band1BoxCap560442 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560442_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_6_valid : leaf_relativeHlawka320Band1BoxCap560442_6.Valid model_relativeHlawka320Band1BoxCap560442 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560442_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_7_valid : leaf_relativeHlawka320Band1BoxCap560442_7.Valid model_relativeHlawka320Band1BoxCap560442 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560442_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_8_valid : leaf_relativeHlawka320Band1BoxCap560442_8.Valid model_relativeHlawka320Band1BoxCap560442 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560442_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_9_valid : leaf_relativeHlawka320Band1BoxCap560442_9.Valid model_relativeHlawka320Band1BoxCap560442 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560442_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_10_valid : leaf_relativeHlawka320Band1BoxCap560442_10.Valid model_relativeHlawka320Band1BoxCap560442 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560442_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_11_valid : leaf_relativeHlawka320Band1BoxCap560442_11.Valid model_relativeHlawka320Band1BoxCap560442 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560442_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_12_valid : leaf_relativeHlawka320Band1BoxCap560442_12.Valid model_relativeHlawka320Band1BoxCap560442 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560442_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_13_valid : leaf_relativeHlawka320Band1BoxCap560442_13.Valid model_relativeHlawka320Band1BoxCap560442 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560442_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_14_valid : leaf_relativeHlawka320Band1BoxCap560442_14.Valid model_relativeHlawka320Band1BoxCap560442 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560442_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_15_valid : leaf_relativeHlawka320Band1BoxCap560442_15.Valid model_relativeHlawka320Band1BoxCap560442 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560442_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_16_valid : leaf_relativeHlawka320Band1BoxCap560442_16.Valid model_relativeHlawka320Band1BoxCap560442 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560442_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560442_17_valid : leaf_relativeHlawka320Band1BoxCap560442_17.Valid model_relativeHlawka320Band1BoxCap560442 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560442) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560442_17 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560442 : tree_relativeHlawka320Band1BoxCap560442.Valid model_relativeHlawka320Band1BoxCap560442 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560442_0_valid,leaf_relativeHlawka320Band1BoxCap560442_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560442_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560442_3_valid,leaf_relativeHlawka320Band1BoxCap560442_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560442_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560442_6_valid,leaf_relativeHlawka320Band1BoxCap560442_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560442_8_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560442_9_valid,leaf_relativeHlawka320Band1BoxCap560442_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560442_11_valid,leaf_relativeHlawka320Band1BoxCap560442_12_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560442_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560442_14_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560442_15_valid,leaf_relativeHlawka320Band1BoxCap560442_16_valid⟩,leaf_relativeHlawka320Band1BoxCap560442_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560442 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(105/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560442.orders model_relativeHlawka320Band1BoxCap560442.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560442,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560442.orders model_relativeHlawka320Band1BoxCap560442.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560442.orders model_relativeHlawka320Band1BoxCap560442.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560442.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560440_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560441_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560440_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560442.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560442.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560442,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560442.signs i (model_relativeHlawka320Band1BoxCap560442.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560442 p (131/40 : ℝ) (105/32:ℚ) (105/73:ℚ) supportGridRelative105d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative105d32n64,support_relativeHlawka320Band1BoxCap560442,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560442 valid_relativeHlawka320Band1BoxCap560442
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(105/32 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560440 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560441 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560442 p ha hb X h he ht

#print axioms solution
