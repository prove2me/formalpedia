-- Prove2me | solution 1 for Hlawka330.b0r54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:30:43.25481+00:00
-- url     : https://prove2.me/submissions/684d79d0-7cb4-4b4f-abe6-0b5e7cbf9388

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

def gridExponentsRelative533d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224020154525, 10224020154528), (10449523619981, 10449523619984), (10676497519665, 10676497519668),
  (10904929279816, 10904929279819), (11134806618128, 11134806618131), (11366117532848, 11366117532851), (11598850292444, 11598850292447),
  (11832993425786, 11832993425789), (12068535712818, 12068535712821), (12305466175686, 12305466175689), (12543774070305, 12543774070308),
  (12783448878310, 12783448878313), (13024480299408, 13024480299411), (13266858244068, 13266858244071), (13510572826558, 13510572826561),
  (13755614358291, 13755614358294), (14001973341472, 14001973341475), (14249640463027, 14249640463030), (14498606588793, 14498606588796),
  (14748862757962, 14748862757965), (15000400177761, 15000400177764), (15253210218357, 15253210218360), (15507284407970, 15507284407973),
  (15762614428194, 15762614428197), (16019192109501, 16019192109504), (16277009426933, 16277009426936), (16536058495959, 16536058495962),
  (16796331568497, 16796331568500), (17057821029097, 17057821029100), (17320519391258, 17320519391261), (17584419293899, 17584419293902),
  (17849513497952, 17849513497955), (18115794883091, 18115794883094), (18383256444574, 18383256444577), (18651891290205, 18651891290208),
  (18921692637405, 18921692637408), (19192653810387, 19192653810390), (19464768237432, 19464768237435), (19738029448259, 19738029448262),
  (20012431071488, 20012431071491), (20287966832191, 20287966832194), (20564630549524, 20564630549527), (20842416134439, 20842416134442),
  (21121317587478, 21121317587481), (21401328996630, 21401328996633), (21682444535270, 21682444535273), (21964658460154, 21964658460157),
  (22247965109486, 22247965109489), (22532358901049, 22532358901052), (22817834330381, 22817834330384), (23104385969027, 23104385969030),
  (23392008462833, 23392008462836), (23680696530295, 23680696530298), (23970444960961, 23970444960964), (24261248613880, 24261248613883),
  (24553102416097, 24553102416100), (24846001361194, 24846001361197), (25139940507872, 25139940507875), (25434914978580, 25434914978583),
  (25730919958175, 25730919958178), (26027950692629, 26027950692632), (26326002487771, 26326002487774), (26625070708060, 26625070708063),
  (26925150775396, 26925150775399)
]

def supportGridRelative533d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative533d160n64[i.val]!⟩

theorem supportGridValidRelative533d160n64 : supportGridRelative533d160n64.Valid (533/373:ℚ) (533/373:ℚ) := by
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
private def cap_relativeHlawka330Band0Box0540_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(119493/50000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0540_0_valid : cap_relativeHlawka330Band0Box0540_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0540_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0540_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(119493/50000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0540_1_valid : cap_relativeHlawka330Band0Box0540_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0540_1) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0540_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0540_2_valid : cap_relativeHlawka330Band0Box0540_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0540_2) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0540_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0540_3_valid : cap_relativeHlawka330Band0Box0540_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0540_3) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0540_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(298231/25000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0540_4_valid : cap_relativeHlawka330Band0Box0540_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0540_4) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0540_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0540_5_valid : cap_relativeHlawka330Band0Box0540_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0540_5) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0540_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2488074228493/2500000000000:ℚ),(2147027/100000000:ℚ),(2147027/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0540_6_valid : cap_relativeHlawka330Band0Box0540_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0540_6) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0540_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(298231/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0540_7_valid : cap_relativeHlawka330Band0Box0540_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0540_7) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0540 : ChartReplay 64 144 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative533d160n64 (by decide) (533/373:ℚ) 54260965524203380768132687850519630326366753700862107219633489218940241688671552137168083605465281426333654216163565227973184616236307478523858322610032474141029352187025495347076284889498213979554601131920788957365611890679899090968946446621120086992324665842681484126862300313877623868785701784758020231905011056252363386027494741547776141733893669589540629598210541249388706367239767092577068410074288437214721938181585522789923583578789227216768798232017736357659480071825529946683707821569081074307347682519432138667849435833332072141909800620452417967477284158457631270494009810619907971555080527379128007861711255087266755996467592956345356901395488898578484267839178066346052796386461099460811250089109885114294105926962322335856818671699490348671442888596693639667168473993272712130250079681165908562222082702964559402888071614291765649782509549023577777341910172711723725799515006561926723314477423317088464044883813130181832111674129740764984600211152529033430615548221543186465644458995908606897978119993256123783068474232560844824470213869363506749567598649001520560135565737383660536898815208895002592635394597788290719388616339116508401902083829589470241636775518171905801057206689709578843433322401934949240861811874338103410265411256298457373662212174279574780846055301172772652096638825115473973959056589642966071758191771037698806165905365132602778854796034871025348326196342517538398169507420838803279039243822763512043457451562704716093008159039134313141721188451363652991215556108691079505592595399888858636764112510362525403025178805990450886442645346063668887904144650448857194308006890066186573839835288126212521713388566610784602911927890494608622909378460920188255106925256137259895210697254800096036232905475346822634584559616937055062108935063452567714811203049667735167182853346490986362845909210952369282086619642152540395559569651176273527237777267743809855826048993059862946261017040887493201335500337772900354484111959337991389898113733176615673387149425251471222826581107263479460588576212017164042211612516013062848490384547110173470841513017819613421345947656517674396540729412134074047760482255854324523178314077848418166158643783702487119205431493432125736451714422027420644379252977114328754652917585460401088637403923915354116342249534816285874290680841694669705783579134279986650517189858889684367234172948453748579565573270154732080049316329719927393075292412564302838719270810985115155263517756774442091807429718963401000106119916307018342749491572861678961178100829528025916295020004817794750096293871759587203009338769134846460698675197455410326146775594725501306870628158411452286585159223598900610754805689213743812765379617426551711940658997673660696103773437456402201127592712744350863155694451065651731886606552313646744388322437129079277711551867619900476695249732178528652426580203573259902116361906760654372498862813438039048233595954767559036348071547717468039243932868012516558434666517726938663795802427486197052821257416546378555042502294876493868845091498815332160516778228235740206028355532465669412246123419030776039179649091804362157650992636369645746891754404011952756980062183205067616510625248602536613735093926855664766274522732558663837629714146200001935912354670254152909576571533883389017047685316244580534600247446052969414095509190645198425962814538062535421479284343275211158931880984884071136536856086894835739858784566520003458663805681425752786888723976337198123924229829753671633105938185180149184694692498838472849051942152660730170972118866647824428077346878468800270162650328949916083211860854328541328453175923746168543596906192000720607411259529074471513328649301824643430136800640889645182016553107247590338107617332561807200629268041911005209348 j.val
  caps := ![cap_relativeHlawka330Band0Box0540_0,cap_relativeHlawka330Band0Box0540_1,cap_relativeHlawka330Band0Box0540_2,cap_relativeHlawka330Band0Box0540_3,cap_relativeHlawka330Band0Box0540_4,cap_relativeHlawka330Band0Box0540_5,cap_relativeHlawka330Band0Box0540_6,cap_relativeHlawka330Band0Box0540_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0540_0 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3688259497154331002202641175435323524586342220395514156565196433421647243786982224042950417555341795968836794818911395503129867496809927445125808158079087475187938219447765955106276284817799380843832796802967062372838998804446855107634289046397057 (-155371191605200028914917/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_1 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3688072792750210459687290269260280780539647070727396068153337485677391921292022624688550156323707805004650554427936622723627080653381827589595601456178013842441082835466506995464501923896278061155686011581000281395510261232619531509197924333199489 (-310726659134390407487577/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_2 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3688318701829354333102731073610191293537100783103495772044951562294122584404719242746757196584288083397016080735295981864519155765750124879752068953950039946989366396694668166210402280696901409406171002178661012764692177428216254163659131826053249 (-155373688488149213320083/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_3 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3688203782768112677789330024756788799865891859426262900071169704536101999998941948891257540170569152169385245044700974185136113239703512602250249924214382248991512958136269480794901070012712898147287017690864652843270664417818744865934505466060929 (-310737694945741825352589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_4 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3678858091695667062537656468346610741517150377349451868625004313577935376896509464043135233292834044845724714434874795534349789292280985909943127106906233274042482582572735093890493979201653751621592588425555436357983667422229755972449446201626753 (-619900606136727765697767/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_5 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3688226808255451467343465780416779536181782034263765995604632228001087533681783974692766701001928581614803527630112842289941072927673377520299860274251755894118734229333960468886123086401327193793538652432470160033089585860073739746089876577366145 (-12429585485690486187/2926000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_6 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687441857931430717171503951286991532123164030762783262241095642434517344711841375744152750298969785520374291207832379169762579146297881360653099021474832499987848082176404081755682907064264153398400711744293057345869005249169707729911500936253698 (-621346994294483043232257/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_7 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686967881921137258027572981974292579132027417225398763115185257109081615155989435522460393345793085942465573843155948763218008496061658826397125697318348729994822463054494937773835474073884685096189081497572549632701188600493442633754213721772290 (-621267137155066906712589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_8 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687941880873102625289776706079750383212466387010418298265014393566827340487101060344419874605186903472953798192120566540726149780032404666373213312228267185261809636853613048574926634992868568905169389815778669861602552373469517123109314637271298 (-155357813741880999602583/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_9 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687481110657018103289620347817355895661746684056800148659897430278465723407483579049595933643042411575224627777504553571455461573825626145078721114269897992007412640843071216323241648540932845124871844529496625260281550235803705145233066851242242 (-310676810142168361227411/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_10 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686872003166733044173713190310006056614463779081463704994745488471397648749226548382070931337092081482326136215606097670227427182535746388999192590450072505297061834543901124854410259116123245017556350229548687126583045021756999783390019735748738 (-621250970190684250067493/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_11 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3686749738870842589290157723660797265280676960724475586163310762840484842892867952228538444614561357407036369437354925922352877177949238490623758295159928102053443760490418050720600978302951033329822749199658952759718219613359537494060994665844998 (-621230366964432753577353/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_12 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687228299141058949110903872128866812185729935693743289026374596539209061387402608815083258347967538328598840688061116217210114707154006736741960387131850380038167737953757422585111600538891305985546691921628652696461025534926837366395199776194690 (-155327751793816061806191/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_13 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687180060224145952835965300344764867466831724220757923975484549571138952874899850292518439741240629183386750099836931441800235782833822043239880220273790877286039691121666255518193127243488334824783240027387761858993066786353159696941404841513222 (-24852115604522677408713/5852000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_14 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687582902064844882722232124359082672234417472946682328913752279817128596838319839793764645153022663629323216385972849693386269066931453472531497894890609265112913884803005079313423225778267330030927539004569490901878164098422878460998185987019015 (-310685378488529257727589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_15 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687382549068682340394464591653997001577820099823647698414954148121154634264167074154741119689109311009426087176691999023903904037897266169091355975592637472095421258463317587498362787713089730595904360022694950782053799645663997954802818290487554 (-310668507245742144782589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_16 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687124059321682577690281840309286652082664480577927783406251747296208196919093776267923145084331270351108890451491823415866839688692728594759344437592585544471268415358793995392772717400718591859409964519863311061920122084098856259222875183190278 (-155323360414491758683809/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0540_17 : ReplayLeaf 144 8 := (decodeReplayLeaf 16 3687117026650210281578019382045127558784078774000787236014614474488063043819089697985495644117157849124620383379946036158157521511997623182866589464121453457936942801132302752576751276097116263988707843623933026354681101556707203032543680978424071 (-310646132111116297062411/73150000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0540 : ChartTree 144 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0540_0)
            (.leaf leaf_relativeHlawka330Band0Box0540_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0540_2)
            (.leaf leaf_relativeHlawka330Band0Box0540_3)))
        (.leaf leaf_relativeHlawka330Band0Box0540_4))
      (.leaf leaf_relativeHlawka330Band0Box0540_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0540_6)
              (.leaf leaf_relativeHlawka330Band0Box0540_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0540_8)
              (.leaf leaf_relativeHlawka330Band0Box0540_9)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0540_10)
              (.leaf leaf_relativeHlawka330Band0Box0540_11))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0540_12)
              (.leaf leaf_relativeHlawka330Band0Box0540_13))))
        (.leaf leaf_relativeHlawka330Band0Box0540_14))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0540_15)
          (.leaf leaf_relativeHlawka330Band0Box0540_16))
        (.leaf leaf_relativeHlawka330Band0Box0540_17)))

private def supportIndex_relativeHlawka330Band0Box0540 {n : ℕ} (start : ℕ) (h : start+n≤144)
    (j : Fin n) : Fin 144 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0540_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0540.support (supportIndex_relativeHlawka330Band0Box0540 0 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0540_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0540.support (supportIndex_relativeHlawka330Band0Box0540 64 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0540_through144 : ∀ j : Fin 16, ((model_relativeHlawka330Band0Box0540.support (supportIndex_relativeHlawka330Band0Box0540 128 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0540 : ∀ j, ((model_relativeHlawka330Band0Box0540.support j).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0540 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0540_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0540 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0540_through128 a
    rwa [hEq] at hValid
  by_cases ht144 : j.val<144
  · let a : Fin 16 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0540 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0540_through144 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0540_0_valid : leaf_relativeHlawka330Band0Box0540_0.Valid model_relativeHlawka330Band0Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0540_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_1_valid : leaf_relativeHlawka330Band0Box0540_1.Valid model_relativeHlawka330Band0Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0540_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_2_valid : leaf_relativeHlawka330Band0Box0540_2.Valid model_relativeHlawka330Band0Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0540_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_3_valid : leaf_relativeHlawka330Band0Box0540_3.Valid model_relativeHlawka330Band0Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0540_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_4_valid : leaf_relativeHlawka330Band0Box0540_4.Valid model_relativeHlawka330Band0Box0540 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0540_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_5_valid : leaf_relativeHlawka330Band0Box0540_5.Valid model_relativeHlawka330Band0Box0540 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0540_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_6_valid : leaf_relativeHlawka330Band0Box0540_6.Valid model_relativeHlawka330Band0Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0540_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_7_valid : leaf_relativeHlawka330Band0Box0540_7.Valid model_relativeHlawka330Band0Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0540_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_8_valid : leaf_relativeHlawka330Band0Box0540_8.Valid model_relativeHlawka330Band0Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0540_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_9_valid : leaf_relativeHlawka330Band0Box0540_9.Valid model_relativeHlawka330Band0Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0540_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_10_valid : leaf_relativeHlawka330Band0Box0540_10.Valid model_relativeHlawka330Band0Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0540_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_11_valid : leaf_relativeHlawka330Band0Box0540_11.Valid model_relativeHlawka330Band0Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0540_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_12_valid : leaf_relativeHlawka330Band0Box0540_12.Valid model_relativeHlawka330Band0Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0540_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_13_valid : leaf_relativeHlawka330Band0Box0540_13.Valid model_relativeHlawka330Band0Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0540_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_14_valid : leaf_relativeHlawka330Band0Box0540_14.Valid model_relativeHlawka330Band0Box0540 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0540_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_15_valid : leaf_relativeHlawka330Band0Box0540_15.Valid model_relativeHlawka330Band0Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0540_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_16_valid : leaf_relativeHlawka330Band0Box0540_16.Valid model_relativeHlawka330Band0Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0540_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0540_17_valid : leaf_relativeHlawka330Band0Box0540_17.Valid model_relativeHlawka330Band0Box0540 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0540) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0540_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0540 : tree_relativeHlawka330Band0Box0540.Valid model_relativeHlawka330Band0Box0540 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0540_0_valid,leaf_relativeHlawka330Band0Box0540_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0540_2_valid,leaf_relativeHlawka330Band0Box0540_3_valid⟩⟩,leaf_relativeHlawka330Band0Box0540_4_valid⟩,leaf_relativeHlawka330Band0Box0540_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0540_6_valid,leaf_relativeHlawka330Band0Box0540_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0540_8_valid,leaf_relativeHlawka330Band0Box0540_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0540_10_valid,leaf_relativeHlawka330Band0Box0540_11_valid⟩,⟨leaf_relativeHlawka330Band0Box0540_12_valid,leaf_relativeHlawka330Band0Box0540_13_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0540_14_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0540_15_valid,leaf_relativeHlawka330Band0Box0540_16_valid⟩,leaf_relativeHlawka330Band0Box0540_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0540 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(533/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0540.orders model_relativeHlawka330Band0Box0540.signs := by
    simpa only [model_relativeHlawka330Band0Box0540,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0540.orders model_relativeHlawka330Band0Box0540.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0540.orders model_relativeHlawka330Band0Box0540.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0540.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0540_0_valid
    · exact cap_relativeHlawka330Band0Box0540_1_valid
    · exact cap_relativeHlawka330Band0Box0540_2_valid
    · exact cap_relativeHlawka330Band0Box0540_3_valid
    · exact cap_relativeHlawka330Band0Box0540_4_valid
    · exact cap_relativeHlawka330Band0Box0540_5_valid
    · exact cap_relativeHlawka330Band0Box0540_6_valid
    · exact cap_relativeHlawka330Band0Box0540_7_valid
  have hExtra : model_relativeHlawka330Band0Box0540.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0540.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0540,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0540.signs i (model_relativeHlawka330Band0Box0540.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0540 p (133/40 : ℝ) (533/160:ℚ) (533/373:ℚ) supportGridRelative533d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative533d160n64,support_relativeHlawka330Band0Box0540,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0540 valid_relativeHlawka330Band0Box0540
private def cap_relativeHlawka330Band0Box0541_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(238821/100000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0541_7_valid : cap_relativeHlawka330Band0Box0541_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0541_7) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0541 : ChartReplay 64 68 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative533d160n64 (by decide) (533/373:ℚ) 68167089710106139032631965153972315163568179994009145106328792693888311214967740642614233407835096211899501509685916896527057005663850103998798638119884692036624614560990303087219711317179011484821800170499377464472187426376261906549712055850466199283616305468829155986658378931776721504773198846892249896043210805265027524166075900594686623493371611520976768001264578515026208458073788088259894475176411681637596378216551121574219282583665116725186058272220190906358712620887705577008345808287527499914470484539103154004602107753226414022303546389151963249532862291007262351470066825023950417862777028243193951529170437102603647488282201021991571269848527239206573370475759648943563206941411262423778202989082009204693760175481574350157146302919840777438712529314259361406517100488179685699184805748759458285516827356094728342406968762024987065171572679609181221753521722607944347500468663497672944562721711629445310848949886002179802996357443600779662794448147377759766813846217140013409975198397980757467820765099781144167354715989086060749033280722558854373600848725809830268043055313754783031074447723980370010542803250941673761141705701494192637919906519792807260709650156262809969300601657637735914373493300441857645033820084828099407741945914486829970808145244564952001636257457665788363444360625526683505157867638343652010518697211721844187951023539628569137753195050740360244503462840431699127540973427608683316801427983689264565128370476161140116899926419868625680026540591988179653394749619330361854550422968934697265670657762418139636226761352922540545601297896680726381548169429305542125362032369607941447269788984288418562046757295606071296490697287078720897463551591141481129235221888957267927217420128936882491437722813749452966015470940676838 j.val
  caps := ![cap_relativeHlawka330Band0Box0540_3,cap_relativeHlawka330Band0Box0540_0,cap_relativeHlawka330Band0Box0540_4,cap_relativeHlawka330Band0Box0540_5,cap_relativeHlawka330Band0Box0540_7,cap_relativeHlawka330Band0Box0540_1,cap_relativeHlawka330Band0Box0540_2,cap_relativeHlawka330Band0Box0541_7,cap_relativeHlawka330Band0Box0540_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0541_0 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3687612074627989141656071626911732319356154522103812852013155414191974747164154993010398968513277579656566538573224951591441660477045648119786151446554205900085745026647408905215174289284086745911182790120772549393590600928249727453468404212764928 (-621375685208882023782589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0541_1 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3679253301785472170315640650203537115065710076117832730229846800173659780866371519985521678098963020227449022801481113516972523291672299164113797408438707081853548745703770244852100852186359232429969199232073783815334640856760815125602645503041666 (-15499179877649133489/3657500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0541_2 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3686183504629607344799091698562850582591702996649961879431154431054493612068247066239609068010145654149648750155621100281969657252048849927510854896711637935058587852004983116670977312394124178893311276061683252062282670890646955213513830419337475 (-12422699254746925911/2926000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0541_3 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3688066333111228613421221507001384756408686187588123220514521860086182021884794762374960754788835328572045491662921112138897477417887585241699191973545061338784382744244119937790465586058774532612212439962610829953650171736345756174824073306771713 (-310726112755069617492423/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0541_4 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3686995231199084409754812293523722100864233835672838328502658774756592812450429117778685837883607135031800327280315745940521122260075687780816372562204170729584689086669363195222329191639060115336823380652283645577172335476413549595708446897017089 (-388294843732105269/91437500000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0541_5 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3688203131594828722001045745534304319673990673590055091847865528906799626375526028093567043455898292029994756230045086587688569170537237209033950806233537903050599642608535253949028361890155322142758370706916164293701451029479551660726426512068865 (-155368821698238597256191/36575000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0541_6 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3687753926216275691319145304036821633070912082236001269570707943713080127051266101599313307247653887247601120443225804286779428187054525208979282043614192966770059789844314112852870761219912585280667746089270717543685051507507700835393911135039616 (-621399585412460589712589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0541_7 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3687759057461757016040106813000953649450624399139784077820707093595774106271078434174324892366382553493481467998370403063782014210543065416861868969616693005099333648254882984352397131234059275850301323920862290259834676677088316966666477524685061 (-310700230962079003482589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0541_8 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3683669064108990090946795726792672307204845922355257084452954545389311019302220836044410528253202249812270318455200102146563486988882201960212511801376884120771941016241597276305096087770672979062793471951216594595274150055497375590023115536834690 (-310355634440795785947411/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0541_9 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3688315862713833939699379417958929198142912203542231390062993282402189436631883573395331163131140282389996757217143021436128792983693826249631366222711210904474195651746073918289032084769436334696916595566019458241280297572950214089752722885775617 (-621494273675897852592589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0541_10 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3687737907353478130744319358594220531662356112095719674788724825513446530507427866812363480410170377429952182004343916047974601592693806466713683640441508747092248984080425553173591300559806492944340832571058852934386554262785050672107539133202560 (-621396884746003055797411/146300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0541 : ChartTree 68 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0541_0)
        (.leaf leaf_relativeHlawka330Band0Box0541_1))
      (.leaf leaf_relativeHlawka330Band0Box0541_2))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0541_3)
            (.leaf leaf_relativeHlawka330Band0Box0541_4))
          (.leaf leaf_relativeHlawka330Band0Box0541_5))
        (.leaf leaf_relativeHlawka330Band0Box0541_6))
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0541_7)
            (.leaf leaf_relativeHlawka330Band0Box0541_8))
          (.leaf leaf_relativeHlawka330Band0Box0541_9))
        (.leaf leaf_relativeHlawka330Band0Box0541_10)))

private def supportIndex_relativeHlawka330Band0Box0541 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0541_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0541.support (supportIndex_relativeHlawka330Band0Box0541 0 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0541_through68 : ∀ j : Fin 4, ((model_relativeHlawka330Band0Box0541.support (supportIndex_relativeHlawka330Band0Box0541 64 (by decide) j)).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0541 : ∀ j, ((model_relativeHlawka330Band0Box0541.support j).witness).Valid supportGridRelative533d160n64 (533/373:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0541 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0541_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0541 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0541_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0541_0_valid : leaf_relativeHlawka330Band0Box0541_0.Valid model_relativeHlawka330Band0Box0541 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0541_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0541_1_valid : leaf_relativeHlawka330Band0Box0541_1.Valid model_relativeHlawka330Band0Box0541 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0541_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0541_2_valid : leaf_relativeHlawka330Band0Box0541_2.Valid model_relativeHlawka330Band0Box0541 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0541_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0541_3_valid : leaf_relativeHlawka330Band0Box0541_3.Valid model_relativeHlawka330Band0Box0541 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0541_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0541_4_valid : leaf_relativeHlawka330Band0Box0541_4.Valid model_relativeHlawka330Band0Box0541 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0541_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0541_5_valid : leaf_relativeHlawka330Band0Box0541_5.Valid model_relativeHlawka330Band0Box0541 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0541_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0541_6_valid : leaf_relativeHlawka330Band0Box0541_6.Valid model_relativeHlawka330Band0Box0541 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0541_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0541_7_valid : leaf_relativeHlawka330Band0Box0541_7.Valid model_relativeHlawka330Band0Box0541 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0541_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0541_8_valid : leaf_relativeHlawka330Band0Box0541_8.Valid model_relativeHlawka330Band0Box0541 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0541_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0541_9_valid : leaf_relativeHlawka330Band0Box0541_9.Valid model_relativeHlawka330Band0Box0541 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0541_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0541_10_valid : leaf_relativeHlawka330Band0Box0541_10.Valid model_relativeHlawka330Band0Box0541 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0541) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0541_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0541 : tree_relativeHlawka330Band0Box0541.Valid model_relativeHlawka330Band0Box0541 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band0Box0541_0_valid,leaf_relativeHlawka330Band0Box0541_1_valid⟩,leaf_relativeHlawka330Band0Box0541_2_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0541_3_valid,leaf_relativeHlawka330Band0Box0541_4_valid⟩,leaf_relativeHlawka330Band0Box0541_5_valid⟩,leaf_relativeHlawka330Band0Box0541_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0541_7_valid,leaf_relativeHlawka330Band0Box0541_8_valid⟩,leaf_relativeHlawka330Band0Box0541_9_valid⟩,leaf_relativeHlawka330Band0Box0541_10_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0541 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(533/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0541.orders model_relativeHlawka330Band0Box0541.signs := by
    simpa only [model_relativeHlawka330Band0Box0541,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0541.orders model_relativeHlawka330Band0Box0541.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0541.orders model_relativeHlawka330Band0Box0541.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0541.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0540_3_valid
    · exact cap_relativeHlawka330Band0Box0540_0_valid
    · exact cap_relativeHlawka330Band0Box0540_4_valid
    · exact cap_relativeHlawka330Band0Box0540_5_valid
    · exact cap_relativeHlawka330Band0Box0540_7_valid
    · exact cap_relativeHlawka330Band0Box0540_1_valid
    · exact cap_relativeHlawka330Band0Box0540_2_valid
    · exact cap_relativeHlawka330Band0Box0541_7_valid
    · exact cap_relativeHlawka330Band0Box0540_6_valid
  have hExtra : model_relativeHlawka330Band0Box0541.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0541.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0541,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0541.signs i (model_relativeHlawka330Band0Box0541.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0541 p (133/40 : ℝ) (533/160:ℚ) (533/373:ℚ) supportGridRelative533d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative533d160n64,support_relativeHlawka330Band0Box0541,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0541 valid_relativeHlawka330Band0Box0541
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(533/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0540 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0541 p ha hb X h he ht

#print axioms solution
