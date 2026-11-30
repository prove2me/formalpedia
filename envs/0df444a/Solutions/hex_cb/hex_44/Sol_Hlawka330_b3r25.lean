-- Prove2me | solution 1 for Hlawka330.b3r25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:11:37.012886+00:00
-- url     : https://prove2.me/submissions/a953738b-b093-4794-84db-303b6bdfd0df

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

def gridExponentsRelative111d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220233750210, 10220233750213), (10441844269232, 10441844269235), (10664819107481, 10664819107484),
  (10889146112669, 10889146112672), (11114813418425, 11114813418428), (11341809433506, 11341809433509), (11570122831571, 11570122831574),
  (11799742541465, 11799742541468), (12030657737997, 12030657738000), (12262857833172, 12262857833175), (12496332467848, 12496332467851),
  (12731071503798, 12731071503801), (12967065016140, 12967065016143), (13204303286135, 13204303286138), (13442776794305, 13442776794308),
  (13682476213871, 13682476213874), (13923392404487, 13923392404490), (14165516406253, 14165516406256), (14408839433986, 14408839433989),
  (14653352871746, 14653352871749), (14899048267598, 14899048267601), (15145917328584, 15145917328587), (15393951915922, 15393951915925),
  (15643144040395, 15643144040398), (15893485857926, 15893485857929), (16144969665341, 16144969665344), (16397587896293, 16397587896296),
  (16651333117355, 16651333117358), (16906198024258, 16906198024261), (17162175438282, 17162175438285), (17419258302782, 17419258302785),
  (17677439679846, 17677439679849), (17936712747078, 17936712747081), (18197070794501, 18197070794504), (18458507221573, 18458507221576),
  (18721015534316, 18721015534319), (18984589342541, 18984589342544), (19249222357177, 19249222357180), (19514908387694, 19514908387697),
  (19781641339615, 19781641339618), (20049415212115, 20049415212118), (20318224095700, 20318224095703), (20588062169970, 20588062169973),
  (20858923701449, 20858923701452), (21130803041498, 21130803041501), (21403694624289, 21403694624292), (21677592964845, 21677592964848),
  (21952492657153, 21952492657156), (22228388372324, 22228388372327), (22505274856822, 22505274856825), (22783146930747, 22783146930750),
  (23061999486168, 23061999486171), (23341827485508, 23341827485511), (23622625959989, 23622625959992), (23904390008106, 23904390008109),
  (24187114794167, 24187114794170), (24470795546858, 24470795546861), (24755427557868, 24755427557871), (25041006180544, 25041006180547),
  (25327526828586, 25327526828589), (25614984974782, 25614984974785), (25903376149784, 25903376149787), (26192695940908, 26192695940911),
  (26482939990979, 26482939990982)
]

def supportGridRelative111d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative111d32n64[i.val]!⟩

theorem supportGridValidRelative111d32n64 : supportGridRelative111d32n64.Valid (111/79:ℚ) (111/79:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (277/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2216310735391/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (60707202747/400000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12216310735391/10000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12216310735391/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(277/80:ℚ)) ⟨12216310735391, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6866995402033/5000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6866995402033/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(277/80:ℚ)) ⟨6866995402033, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (277/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2406344963/1911300000:ℚ),(3362896347/1592750000:ℚ),(727283/1000000:ℚ),(2216310735391/10000000000000:ℚ),(60707202747/400000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0250_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0250_0_valid : cap_relativeHlawka330Band3Box0250_0.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0250_0) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0250_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0250_1_valid : cap_relativeHlawka330Band3Box0250_1.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0250_1) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0250_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(473959/50000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0250_2_valid : cap_relativeHlawka330Band3Box0250_2.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0250_2) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0250_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(43087/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0250_3_valid : cap_relativeHlawka330Band3Box0250_3.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0250_3) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0250_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(947417/100000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0250_4_valid : cap_relativeHlawka330Band3Box0250_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0250_4) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0250_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(473959/50000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0250_5_valid : cap_relativeHlawka330Band3Box0250_5.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0250_5) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0250_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961247687197/10000000000000:ℚ),(861243/50000000:ℚ),(861243/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0250_6_valid : cap_relativeHlawka330Band3Box0250_6.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0250_6) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0250_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(947417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0250_7_valid : cap_relativeHlawka330Band3Box0250_7.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0250_7) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0250 : ChartReplay 64 91 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative111d32n64 (by decide) (111/79:ℚ) 2050614237895636089285105325598437627727070941905368562979577423222097689940581879128185464288362447560347802944412107365447407005120938811660728991627122581010553983240386268364011241972121084202636737749979775887630794891897199842817922419128111777610143103063470908794011689750209844492840302000007687191494389798997597195630979057549516426265266759727259294550825252519195138516319334553526485146687491163230472994496973656669600459433702420789622532218245746417372946923512300150689091944830652173008698839131166399951286174168970267117159750457180945698323707964031611432895306224695504602313672757320808622273555510457875689472383809545278715490138561154661063545497980217481772216229798240858351904433249349005883646860694161526599061518083102336459329166181908976008595548140841855783145299161436729635690720481689432664901882072310993369584199044096374419048641479393790428776468808625097331371845954362923068865811241294681538012301133768973892380738505750148277114320679007488321527342377440175698729398034761887583202349228111516305306024790470965975159099115024462530181258335891046367349201258134760475645472517262436210867990814529042282669162432555879772450100727825303803058498779539639654753846649338429129799639045101532661007957004121856780359398075800126353135654158925065395920295055833892199639935774106796923898033202916866262491585248690354742573972415474401216336865003407725948241343687452259215302282940666198889478100224393190650869810425404095028059878311201222286350438579809560773350220730157067554279282391823347220565730599408144663516289207642842702580443362378877633044372484078173651534185059437740926619453255525576966499511682691518329165596463085831715844822274379235599212763225873265604324563901258110788213362018478180962113025239448729970355268997367756697753460256554761377747124849896416636059874672472422422691961942052632717552244633974169725041868219142055775182549119814298311177005020971288767227408687464803849916866000304541724145992287804957635231608305700731687604804367586448949580859769702754099944670009791096684555156022565845933240773043879321348333433440390184895774080300120567201731823144878330077419712506706556553899833913450374803232665573595111415117182409063777986837633419330509040415475791430386995564037605852035796053679745483816824224005189286156770593751137195058103246872610737104 j.val
  caps := ![cap_relativeHlawka330Band3Box0250_0,cap_relativeHlawka330Band3Box0250_1,cap_relativeHlawka330Band3Box0250_2,cap_relativeHlawka330Band3Box0250_3,cap_relativeHlawka330Band3Box0250_4,cap_relativeHlawka330Band3Box0250_5,cap_relativeHlawka330Band3Box0250_6,cap_relativeHlawka330Band3Box0250_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0250_0 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3953889880156680611477910453357224859740189846672870819885119813759609646178789002283995680322065954706787249139385112452403225730367159559341749068646381980426822609768533144448976503268801675343495713801657996074151435360258891425980327782932609 (-3626660417478059126338413/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_1 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3952433596223312291018466459174101964500305227055699940924729143494094574633313652530389015603794614163536431763233494664916947626751846950295597907363817582143631489649282897975077524416681645592309308704820978874623430326480572284444049186840705 (-3625324641003988765786707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_2 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3952568597468647137010461927187203709340279896313398534281531950156692619669851951920383082987437567303189086526299149797251437611065098230189396688320139051972034777144262148135205296408820491497574969644562470677193815035022347153942279157796993 (-3625448498798375772147501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_3 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3936611752414520032559664682171167819440234225614445913418197971369202731456996419080581757788481649999046448056296549782715458964258226906200222957660708888304369307502500125460814151815744042601488336405923859746885042620068411700335487329075329 (-451351534538478902977467/99546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_4 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3952750352955806052155229320605775150008726780527593716350872637005535513713317925917963422355789122913703183086501876732385362495389323174777491983549801120051683081065025303021161444416347297906379165749307916438666873772262781209045578036883585 (-3625615228688571797812743/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_5 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3953537126565023288139010595536775499306486683651692557713838645572210944266198627734968632941933390520803709950895966874259041261124429156124590009224433552936737187940784617452327730235568251446431004478287942056234523857491497589160737235386627 (-3626336829794036830261707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_6 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3952658068677931943544860917586290525389718532694383974514060457854399932391580571121321876835844065147103706570714866592891033085242325687902877145580764159732135695845029473581600779357724983403953249591110110664153553518871743496523643978629379 (-3625530507451263393522501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_7 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3952458132432671383062208877023726702220701453896639332076363836857822403110617036081092247605914624978145527305848155220057691851598436654071466931370467341766762566167787709872221327706680751373993375733539280455767027556341960875913916308898051 (-725069434417592830831659/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_8 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3953347426763793602443027597390850438101406076880716290009932488541424220841398933299492413060438145999075811716947567904690981505181172300923453636569628570619671408520009190824593597699277727271817510913388903782774282375162302482610227438375042 (-1813081441775996437666971/398187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_9 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3953929679867827531810213464744742181323030626258904383759147345550876590178654156878757144747795904537582206758653242764929042157495314851022552473101447553189118959083778361776115474592341353905172905682053685439583070371772341720875046995525762 (-725339389151406436752723/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_10 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3951414822596307563625391533880880383833833280798370164834712107965573077482926434527766484483570469721489377945851034723195951539812261391647419042178881357443136806811380173344526337813647627894578189985177187621061807002067233079506843728462087 (-906097556921260726520559/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_11 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3953808822106231390232312640865902667156277064647251864077485843891365144041513817299447042016873509915302780870046393340072897072790653463367015465149697800343196761878469316337739371848930201779053914598305075081311177949756280565011209404399879 (-3626586152337152559747501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0250_12 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3948906086353662239475222336483454618258715727124240739325314476724038388679938920478322360667810056822944046369070670240169597787358461192009640419821007453776234587635641996639025296575019613808497246659754660522461667321181970479407654691782919 (-724417809194453618184159/159275000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0250 : ChartTree 91 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0250_0)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0250_1)
            (.leaf leaf_relativeHlawka330Band3Box0250_2)))
        (.leaf leaf_relativeHlawka330Band3Box0250_3))
      (.leaf leaf_relativeHlawka330Band3Box0250_4))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0250_5)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0250_6)
              (.leaf leaf_relativeHlawka330Band3Box0250_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0250_8)
            (.leaf leaf_relativeHlawka330Band3Box0250_9)))
        (.leaf leaf_relativeHlawka330Band3Box0250_10))
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band3Box0250_11)
        (.leaf leaf_relativeHlawka330Band3Box0250_12)))

private def supportIndex_relativeHlawka330Band3Box0250 {n : ℕ} (start : ℕ) (h : start+n≤91)
    (j : Fin n) : Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0250_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0250.support (supportIndex_relativeHlawka330Band3Box0250 0 (by decide) j)).witness).Valid supportGridRelative111d32n64 (111/79:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0250_through91 : ∀ j : Fin 27, ((model_relativeHlawka330Band3Box0250.support (supportIndex_relativeHlawka330Band3Box0250 64 (by decide) j)).witness).Valid supportGridRelative111d32n64 (111/79:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0250 : ∀ j, ((model_relativeHlawka330Band3Box0250.support j).witness).Valid supportGridRelative111d32n64 (111/79:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0250 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0250_through64 a
    rwa [hEq] at hValid
  by_cases ht91 : j.val<91
  · let a : Fin 27 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0250 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0250_through91 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0250_0_valid : leaf_relativeHlawka330Band3Box0250_0.Valid model_relativeHlawka330Band3Box0250 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0250_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_1_valid : leaf_relativeHlawka330Band3Box0250_1.Valid model_relativeHlawka330Band3Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0250_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_2_valid : leaf_relativeHlawka330Band3Box0250_2.Valid model_relativeHlawka330Band3Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0250_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_3_valid : leaf_relativeHlawka330Band3Box0250_3.Valid model_relativeHlawka330Band3Box0250 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0250_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_4_valid : leaf_relativeHlawka330Band3Box0250_4.Valid model_relativeHlawka330Band3Box0250 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0250_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_5_valid : leaf_relativeHlawka330Band3Box0250_5.Valid model_relativeHlawka330Band3Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0250_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_6_valid : leaf_relativeHlawka330Band3Box0250_6.Valid model_relativeHlawka330Band3Box0250 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0250_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_7_valid : leaf_relativeHlawka330Band3Box0250_7.Valid model_relativeHlawka330Band3Box0250 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0250_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_8_valid : leaf_relativeHlawka330Band3Box0250_8.Valid model_relativeHlawka330Band3Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0250_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_9_valid : leaf_relativeHlawka330Band3Box0250_9.Valid model_relativeHlawka330Band3Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0250_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_10_valid : leaf_relativeHlawka330Band3Box0250_10.Valid model_relativeHlawka330Band3Box0250 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0250_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_11_valid : leaf_relativeHlawka330Band3Box0250_11.Valid model_relativeHlawka330Band3Box0250 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0250_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0250_12_valid : leaf_relativeHlawka330Band3Box0250_12.Valid model_relativeHlawka330Band3Box0250 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0250) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0250_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0250 : tree_relativeHlawka330Band3Box0250.Valid model_relativeHlawka330Band3Box0250 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0250_0_valid,⟨leaf_relativeHlawka330Band3Box0250_1_valid,leaf_relativeHlawka330Band3Box0250_2_valid⟩⟩,leaf_relativeHlawka330Band3Box0250_3_valid⟩,leaf_relativeHlawka330Band3Box0250_4_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0250_5_valid,⟨leaf_relativeHlawka330Band3Box0250_6_valid,leaf_relativeHlawka330Band3Box0250_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0250_8_valid,leaf_relativeHlawka330Band3Box0250_9_valid⟩⟩,leaf_relativeHlawka330Band3Box0250_10_valid⟩,⟨leaf_relativeHlawka330Band3Box0250_11_valid,leaf_relativeHlawka330Band3Box0250_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0250 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(111/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0250.orders model_relativeHlawka330Band3Box0250.signs := by
    simpa only [model_relativeHlawka330Band3Box0250,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0250.orders model_relativeHlawka330Band3Box0250.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0250.orders model_relativeHlawka330Band3Box0250.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0250.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0250_0_valid
    · exact cap_relativeHlawka330Band3Box0250_1_valid
    · exact cap_relativeHlawka330Band3Box0250_2_valid
    · exact cap_relativeHlawka330Band3Box0250_3_valid
    · exact cap_relativeHlawka330Band3Box0250_4_valid
    · exact cap_relativeHlawka330Band3Box0250_5_valid
    · exact cap_relativeHlawka330Band3Box0250_6_valid
    · exact cap_relativeHlawka330Band3Box0250_7_valid
  have hExtra : model_relativeHlawka330Band3Box0250.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0250.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0250,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0250.signs i (model_relativeHlawka330Band3Box0250.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0250 p (277/80 : ℝ) (111/32:ℚ) (111/79:ℚ) supportGridRelative111d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative111d32n64,support_relativeHlawka330Band3Box0250,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0250 valid_relativeHlawka330Band3Box0250
private def cap_relativeHlawka330Band3Box0251_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(43087/25000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0251_4_valid : cap_relativeHlawka330Band3Box0251_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0251_4) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0251 : ChartReplay 64 92 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative111d32n64 (by decide) (111/79:ℚ) 318275412660941528934593975462012834201482042722208475504558369022631486636307908274840523169480150266492440825640172014840892332542861132345516629319643907155682566911744261618186977648270791724016829286461542985981793359481475399726356685723299201921206215450380463744353406222918931345198444697762527273762878126916597348844104035374929842270507837439825685041661175853789944302156166482139523110686632373450717244335701809056971954034811221073663886750660192230731728472961480591306775571191917254552084301523692225147006780317173481100165165733148169758970179675125167227722533174391222476433635269331562758040409240165281980131127000765718982862633560647067446629980516396723605608592675955970930312385709436026988163720104964892879914009643360802803099550791815677596095387768611277711994652703926086043391704115342076829541152573566986255242570462528542343645175130934406647322594370076751270991325819214434491867993127912906881411686250979428895192801975327148845500312294530613339281458870151501403577114548244402101802192247184105831477284667071659956556717016084088400548210939405969635163267009298129914819822499172410815714926299242004553097687606002607752202905637002110211707974095618632657330686872142413050384856705252984340593204594195931855615420369368445041199599741339154234632145651789948601064485913254230933043784637932958553863145857779729508329859602696479083871617070272907533051004480726735477333069113504548571763437093047333975208212254714249406420117225946392349401933242226077792583704340193644642803038353227085997986364059649224614621138961554515517631318677345338254869920974846403936631481053299920823435446979043776488250557039637718746708670395229903870586574423523244337366501030733673606088011415368392521321477998589603703033520404634402789189685507842349116809827301425466581925402752877963711586417268442028073546907737444333387197214836224816882144398186220629370012684391472404857205306265388646137716585011071041530350821592802268120029619149056963317254993236153922528645611398868913697575455346704708602763906055937847021526424363005142570746217885328968247517287232349088137191755834560621608001137780663511751650601997692853813492345848575314625713647969914345118918425925519749869706028154697154946259115096413622146734036167860765811517613535138510458876640282875490797281606541936428222975022502353582721145083814234397692541041 j.val
  caps := ![cap_relativeHlawka330Band3Box0250_5,cap_relativeHlawka330Band3Box0250_0,cap_relativeHlawka330Band3Box0250_1,cap_relativeHlawka330Band3Box0250_3,cap_relativeHlawka330Band3Box0251_4,cap_relativeHlawka330Band3Box0250_6,cap_relativeHlawka330Band3Box0250_7,cap_relativeHlawka330Band3Box0250_2,cap_relativeHlawka330Band3Box0250_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0251_0 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3953339195933477961070021183628114298127521906242909128830497915712283867512602947135567770553267894326165324202501973939437550208268443102820486078530868063029202313158714055473522445014337182387476258691830687709797609045272865787886523854209280 (-725231057324801315190597/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_1 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3953096256204511543182309268296315457145279089795067023040492861466416949706558407394053740969973872807992806433744253809341478432260395592632749545640479747322470306070868625295290816998670214681782661843129946240171334883494245629970837215494402 (-3625932526488870073449207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_2 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3948474332419133232159993517650806689474700289497099464515434651893214915939029639901725505346183139975207986241770345333710104639402263113686895615465723929497361160297348360439324650631873213321740452432164612440643595004165319419146545986539650 (-7073619288144836872353/1555419921875000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_3 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3953802961546671069317898006984544481617185503383398811558587313288314814248477681234756373348964958208396589347944744916670289045898648082554847069085935699962805753006598282853222618381749134248285468910005566026767677657141605168338822467535106 (-906645183849730639176809/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_4 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3949931293572717511308496192933779868589532715515825331594343400694754600326384970553978131801326840249630673980836612567418777609127917255934838274377655879908957566232328300158903788961176126276404921477695869215024629653049600738513525065719938 (-724605888045118700304159/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_5 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3952711569074983033222962150946962088584628592851452972895054999055194957788280100526019977481821129521373031602274243189405596219729427845591956682181211453477288656539675773721870285151215963347475672153343053408376870133737784736705099227316481 (-3625579627615810599615321/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_6 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3953169708550998267487933107584600453692114878283424009711606793779387719592459506912983888176853886498649452738654183362748802505691737684552474004359032639718479491799238739515847661031024198083659201263754231752895982927073608920760158477992193 (-72519998141510347114217/15927500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_7 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3953069271583603554673779063867924087469338414448298254422255966798621370801359557679869782326237286779410773881683638201574036495243053157504322161409073951263355444607322204986277323664045963829137225932519160570043636185640614100923423681290368 (-3625907710851423979947501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_8 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3952044064364548074894930393555430562386417895072573342609869336369875370758814717704508857481880298642100823213950651636101598777674035081666033089063375589209521780485260954749577920009505275149683829709277020528096403214101342253776324929175680 (-906241843412157174939309/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_9 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3952251215609800671210543433743022361457426764024936247058144329808210511270263065091068311556557274801361817892403703168590331483702527495697716971931686776670347702217100088941273886192223744639555280667071980261861738096046284474177720752390401 (-3625157427353928525785001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_10 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3952895095753475972181618912221949028773893887336408778163833175216173835272500247901184044623348068401107262545231197828026938087819537653304182415148604987210096559870669130404532010954191282750039770211105163742645071548796545706290330473185537 (-453218497631452699271217/99546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_11 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3953469378496507876793825878051450342607871287258318531864004741289477758799224069518351920729857557132709037378554926782904439152553300101659410178725187815727332279708663825060327400851918689960183738429024255817710341241626007632777012054704385 (-725254949223270387855553/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0251_12 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 3953792412539463334373080672229080566471318438701602056859840227285783809310094223025826122071709665916625864547538445177512899586144310853259641858196884056337562733270637982783945369420074770662126679915038825895090909972058538288110799831433344 (-725314207331963813536659/159275000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0251 : ChartTree 92 9 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band3Box0251_0)
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0251_1)
              (.leaf leaf_relativeHlawka330Band3Box0251_2))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0251_3)
              (.leaf leaf_relativeHlawka330Band3Box0251_4)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0251_5)
            (.leaf leaf_relativeHlawka330Band3Box0251_6)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0251_7)
          (.leaf leaf_relativeHlawka330Band3Box0251_8)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0251_9)
            (.leaf leaf_relativeHlawka330Band3Box0251_10))
          (.leaf leaf_relativeHlawka330Band3Box0251_11))
        (.leaf leaf_relativeHlawka330Band3Box0251_12)))

private def supportIndex_relativeHlawka330Band3Box0251 {n : ℕ} (start : ℕ) (h : start+n≤92)
    (j : Fin n) : Fin 92 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0251_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0251.support (supportIndex_relativeHlawka330Band3Box0251 0 (by decide) j)).witness).Valid supportGridRelative111d32n64 (111/79:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0251_through92 : ∀ j : Fin 28, ((model_relativeHlawka330Band3Box0251.support (supportIndex_relativeHlawka330Band3Box0251 64 (by decide) j)).witness).Valid supportGridRelative111d32n64 (111/79:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0251 : ∀ j, ((model_relativeHlawka330Band3Box0251.support j).witness).Valid supportGridRelative111d32n64 (111/79:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0251 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0251_through64 a
    rwa [hEq] at hValid
  by_cases ht92 : j.val<92
  · let a : Fin 28 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0251 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0251_through92 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0251_0_valid : leaf_relativeHlawka330Band3Box0251_0.Valid model_relativeHlawka330Band3Box0251 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band3Box0251_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_1_valid : leaf_relativeHlawka330Band3Box0251_1.Valid model_relativeHlawka330Band3Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0251_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_2_valid : leaf_relativeHlawka330Band3Box0251_2.Valid model_relativeHlawka330Band3Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0251_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_3_valid : leaf_relativeHlawka330Band3Box0251_3.Valid model_relativeHlawka330Band3Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0251_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_4_valid : leaf_relativeHlawka330Band3Box0251_4.Valid model_relativeHlawka330Band3Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0251_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_5_valid : leaf_relativeHlawka330Band3Box0251_5.Valid model_relativeHlawka330Band3Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0251_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_6_valid : leaf_relativeHlawka330Band3Box0251_6.Valid model_relativeHlawka330Band3Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0251_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_7_valid : leaf_relativeHlawka330Band3Box0251_7.Valid model_relativeHlawka330Band3Box0251 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0251_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_8_valid : leaf_relativeHlawka330Band3Box0251_8.Valid model_relativeHlawka330Band3Box0251 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0251_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_9_valid : leaf_relativeHlawka330Band3Box0251_9.Valid model_relativeHlawka330Band3Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0251_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_10_valid : leaf_relativeHlawka330Band3Box0251_10.Valid model_relativeHlawka330Band3Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0251_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_11_valid : leaf_relativeHlawka330Band3Box0251_11.Valid model_relativeHlawka330Band3Box0251 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0251_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0251_12_valid : leaf_relativeHlawka330Band3Box0251_12.Valid model_relativeHlawka330Band3Box0251 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0251) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0251_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0251 : tree_relativeHlawka330Band3Box0251.Valid model_relativeHlawka330Band3Box0251 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0251_0_valid,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0251_1_valid,leaf_relativeHlawka330Band3Box0251_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0251_3_valid,leaf_relativeHlawka330Band3Box0251_4_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0251_5_valid,leaf_relativeHlawka330Band3Box0251_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0251_7_valid,leaf_relativeHlawka330Band3Box0251_8_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0251_9_valid,leaf_relativeHlawka330Band3Box0251_10_valid⟩,leaf_relativeHlawka330Band3Box0251_11_valid⟩,leaf_relativeHlawka330Band3Box0251_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0251 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(111/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0251.orders model_relativeHlawka330Band3Box0251.signs := by
    simpa only [model_relativeHlawka330Band3Box0251,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0251.orders model_relativeHlawka330Band3Box0251.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0251.orders model_relativeHlawka330Band3Box0251.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0251.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0250_5_valid
    · exact cap_relativeHlawka330Band3Box0250_0_valid
    · exact cap_relativeHlawka330Band3Box0250_1_valid
    · exact cap_relativeHlawka330Band3Box0250_3_valid
    · exact cap_relativeHlawka330Band3Box0251_4_valid
    · exact cap_relativeHlawka330Band3Box0250_6_valid
    · exact cap_relativeHlawka330Band3Box0250_7_valid
    · exact cap_relativeHlawka330Band3Box0250_2_valid
    · exact cap_relativeHlawka330Band3Box0250_4_valid
  have hExtra : model_relativeHlawka330Band3Box0251.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0251.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0251,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0251.signs i (model_relativeHlawka330Band3Box0251.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0251 p (277/80 : ℝ) (111/32:ℚ) (111/79:ℚ) supportGridRelative111d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative111d32n64,support_relativeHlawka330Band3Box0251,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0251 valid_relativeHlawka330Band3Box0251
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (277/80 : ℝ)≤p) (hb : p≤(111/32 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0250 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0251 p ha hb X h he ht

#print axioms solution
