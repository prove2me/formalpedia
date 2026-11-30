-- Prove2me | solution 1 for Hlawka330.b3r17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:00:46.554694+00:00
-- url     : https://prove2.me/submissions/e9a1d673-f6ef-4806-bcdf-568952a43feb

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

def gridExponentsRelative1107d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220478422295, 10220478422298), (10442340413348, 10442340413351), (10665573494411, 10665573494414),
  (10890165484443, 10890165484446), (11116104488722, 11116104488725), (11343378888048, 11343378888051), (11571977328506, 11571977328509),
  (11801888711745, 11801888711748), (12033102185747, 12033102185750), (12265607136048, 12265607136051), (12499393177391, 12499393177394),
  (12734450145777, 12734450145780), (12970768090893, 12970768090896), (13208337268895, 13208337268898), (13447148135524, 13447148135527),
  (13687191339541, 13687191339544), (13928457716444, 13928457716447), (14170938282483, 14170938282486), (14414624228923, 14414624228926),
  (14659506916562, 14659506916565), (14905577870486, 14905577870489), (15152828775042, 15152828775045), (15401251469024, 15401251469027),
  (15650837941058, 15650837941061), (15901580325174, 15901580325177), (16153470896564, 16153470896567), (16406502067499, 16406502067502),
  (16660666383416, 16660666383419), (16915956519154, 16915956519157), (17172365275341, 17172365275344), (17429885574912, 17429885574915),
  (17688510459763, 17688510459766), (17948233087533, 17948233087536), (18209046728500, 18209046728503), (18470944762595, 18470944762598),
  (18733920676522, 18733920676525), (18997968060987, 18997968060990), (19263080608016, 19263080608019), (19529252108379, 19529252108382),
  (19796476449096, 19796476449099), (20064747611033, 20064747611036), (20334059666577, 20334059666580), (20604406777396, 20604406777399),
  (20875783192270, 20875783192273), (21148183244991, 21148183244994), (21421601352342, 21421601352345), (21696032012136, 21696032012139),
  (21971469801314, 21971469801317), (22247909374114, 22247909374117), (22525345460294, 22525345460297), (22803772863409, 22803772863412),
  (23083186459143, 23083186459146), (23363581193695, 23363581193698), (23644952082214, 23644952082217), (23927294207279, 23927294207282),
  (24210602717428, 24210602717431), (24494872825728, 24494872825731), (24780099808394, 24780099808397), (25066279003439, 25066279003442),
  (25353405809374, 25353405809377), (25641475683937, 25641475683940), (25930484142861, 25930484142864), (26220426758683, 26220426758686),
  (26511299159580, 26511299159583)
]

def supportGridRelative1107d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1107d320n64[i.val]!⟩

theorem supportGridValidRelative1107d320n64 : supportGridRelative1107d320n64.Valid (1107/787:ℚ) (1107/787:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (553/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2220733860551/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (15211392059/100000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12220733860551/10000000000000 : ℝ) ^ (553/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12220733860551/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(553/160:ℚ)) ⟨12220733860551, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13741873066451/10000000000000 : ℝ) ^ (553/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13741873066451/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(553/160:ℚ)) ⟨13741873066451, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (553/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(4795433807/3815700000:ℚ),(6722619783/3179750000:ℚ),(727283/1000000:ℚ),(2220733860551/10000000000000:ℚ),(15211392059/100000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0170_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001331/5000000000000:ℚ),(17501/10000000:ℚ),(17501/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0170_0_valid : cap_relativeHlawka330Band3Box0170_0.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0170_0) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0170_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(499021420911/500000000000:ℚ),(43729/25000000:ℚ),(1740737/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0170_1_valid : cap_relativeHlawka330Band3Box0170_1.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0170_1) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0170_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005851/5000000000000:ℚ),(17501/10000000:ℚ),(957873/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0170_2_valid : cap_relativeHlawka330Band3Box0170_2.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0170_2) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0170_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(499021420911/500000000000:ℚ),(1740737/100000000:ℚ),(43729/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0170_3_valid : cap_relativeHlawka330Band3Box0170_3.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0170_3) (p:=(553/160:ℚ)) (caps:=![⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0170_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000005851/5000000000000:ℚ),(957873/100000000:ℚ),(17501/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0170_4_valid : cap_relativeHlawka330Band3Box0170_4.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0170_4) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0170_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990214208617/5000000000000:ℚ),(1740737/100000000:ℚ),(957361/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0170_5_valid : cap_relativeHlawka330Band3Box0170_5.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0170_5) (p:=(553/160:ℚ)) (caps:=![⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0170_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005851/5000000000000:ℚ),(957873/100000000:ℚ),(957873/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0170_6_valid : cap_relativeHlawka330Band3Box0170_6.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0170_6) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0170_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990214208617/5000000000000:ℚ),(957361/100000000:ℚ),(1740737/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0170_7_valid : cap_relativeHlawka330Band3Box0170_7.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0170_7) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0170 : ChartReplay 64 56 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1107d320n64 (by decide) (1107/787:ℚ) 3223580727506289706932271848750923891526703328506881400866381721272442730874360606873502966438834688675765117419556026342744020861747888224291003065905176079388280700783823199991123280720327609669887963750900134494524354107007830632614793657427745238070102063120851986891273932232428031483444338637727703302952999241666042280396776503780149819861459061189926290745021805969602424021791773794340615767772518115011869087488641812156598120695780703912001220543189987902937690505909999626734250768576734319395792175705409332957922143621314643088748379471349088737080984462243215206219691122709804662549913843418053487558684873549372489867333842602734965495190413091082591198418951936496253107715072217455903068262857154292910108656685041046739813490388900842078495176748031432887240920921254128222447285895880080331330285831853480811115558213446569884435697811870255170286260611067383200935267390458307771199606198070797238632703179285210457077521161377605105443363047839850945439264680477888795648719740359820277892859120096108815992793839963133639635377612685184334062747404373855437804492885536289383047739531575577519372170162597640841018946441278630460736306459831942956582166652335046691592228803484404138459863052209093609944983117559666234426454128004142735762478907852633866001002714902541232857465848998298187474271576364879075448964532570911999589576650566173340707169249950139956310238287879763362144674295306866170379831229988939488937019420 j.val
  caps := ![cap_relativeHlawka330Band3Box0170_0,cap_relativeHlawka330Band3Box0170_1,cap_relativeHlawka330Band3Box0170_2,cap_relativeHlawka330Band3Box0170_3,cap_relativeHlawka330Band3Box0170_4,cap_relativeHlawka330Band3Box0170_5,cap_relativeHlawka330Band3Box0170_6,cap_relativeHlawka330Band3Box0170_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0170_0 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3941864194267776657411400612424865936188828457313124471204855009232389573280868567747874359893348161638155702659665984365492325627018730237066998097901928542419885246804306105751922774434235707460253430952413299255993915801106468297521375850402048 (-577456569909147533343/127190000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0170_1 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3935592978787515650486801070733119471097365986704974053390604182710904734188009218247488012852820434903541097096715348873391802682098875185298062693955575417864557006850245780188105149566853134461328584171782650920995016140279542698181828571173120 (-2882689444131105704969931/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0170_2 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3936226935050335804162933867984116591485442659870092547119385698889799382913116483431932471687250773318406312222550190542884988612244107833381531729989798421447253664737896561702440435917188410489857131326225528120368992533666773015106787397210368 (-720788438325520385806197/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0170_3 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3941471276307932966680843016050765628234236531845916749933219571530606443748767015686532690539264120316479551308208040133015183138789390817227291282507662750083186724220475851312284612278313171782830798319271882462776822720171869485456776096653440 (-721748772791619644607447/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0170_4 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3935380097217360062482089943452010581265892440200908421931097011951896186324360291242589015271871241822981408065883808485675704446700692590441675289784988942634797978120590430267584939145008173621528140876604465146665626177300106855628119405056128 (-144126673462508102451/31797500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0170_5 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3940347741922924041325107990370974923261317726379740155138910833307464297331649098686331241078355168782285455465082136094064717613314822683612485513237199780009940396155206734907012910648712050309491417234164770456239105355237178011304333288018180 (-2886172114692929602361991/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0170_6 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3941758131163203581654770210839722840093861975709302001771786662567869042199150674454905662340010121837304694630282046364761357979110719937461945002244528599335382872478150641279675556457158231211670105363741929812252344974064861048298199649227012 (-1443602565058348434822639/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0170_7 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3941743258365386619870510691370028172077644258377844242688459025249492728698419151980951438853333713761376298170161227910389876944343455202006156085202523206764147378542752378763874013221656958590735267926009223684836581116841321377390544724639874 (-2887194297083008545715139/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0170_8 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3935651662523910865290972462618825544643720146204163637335746263617955737026169021087475995193840541277310255891227346245540056277789921152017891384146354147572715261419354369385679173213981467782005856697484104933951599568240392898481922240204930 (-720683094158719829141713/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0170_9 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3940794967734691938782808496910548435440798140746535031704066784570571665887368171482420703648402018473771331845256975527708002772986268201497680793285929895265659759954448877255046507458105521860094366486254437944322933579992189220672434257014914 (-2886499730705410402945139/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0170_10 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3939566698638610366603247864002254146624586421609014968077792455162613023168008257968872072666037778236974704715455676752702096382722062180767016039550839518344492190485510568854943854570365714817308811911655402890650363870784663796704682848559234 (-1442799999080793586886713/317975000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0170 : ChartTree 56 8 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0170_0)
              (.leaf leaf_relativeHlawka330Band3Box0170_1))
            (.leaf leaf_relativeHlawka330Band3Box0170_2))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0170_3)
            (.leaf leaf_relativeHlawka330Band3Box0170_4)))
        (.leaf leaf_relativeHlawka330Band3Box0170_5))
      (.leaf leaf_relativeHlawka330Band3Box0170_6))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band3Box0170_7)
          (.leaf leaf_relativeHlawka330Band3Box0170_8))
        (.leaf leaf_relativeHlawka330Band3Box0170_9))
      (.leaf leaf_relativeHlawka330Band3Box0170_10))

private theorem support_relativeHlawka330Band3Box0170 : ∀ j, ((model_relativeHlawka330Band3Box0170.support j).witness).Valid supportGridRelative1107d320n64 (1107/787:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0170_0_valid : leaf_relativeHlawka330Band3Box0170_0.Valid model_relativeHlawka330Band3Box0170 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0170_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0170_1_valid : leaf_relativeHlawka330Band3Box0170_1.Valid model_relativeHlawka330Band3Box0170 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0170_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0170_2_valid : leaf_relativeHlawka330Band3Box0170_2.Valid model_relativeHlawka330Band3Box0170 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0170_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0170_3_valid : leaf_relativeHlawka330Band3Box0170_3.Valid model_relativeHlawka330Band3Box0170 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0170_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0170_4_valid : leaf_relativeHlawka330Band3Box0170_4.Valid model_relativeHlawka330Band3Box0170 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0170_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0170_5_valid : leaf_relativeHlawka330Band3Box0170_5.Valid model_relativeHlawka330Band3Box0170 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0170_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0170_6_valid : leaf_relativeHlawka330Band3Box0170_6.Valid model_relativeHlawka330Band3Box0170 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0170_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0170_7_valid : leaf_relativeHlawka330Band3Box0170_7.Valid model_relativeHlawka330Band3Box0170 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0170_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0170_8_valid : leaf_relativeHlawka330Band3Box0170_8.Valid model_relativeHlawka330Band3Box0170 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0170_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0170_9_valid : leaf_relativeHlawka330Band3Box0170_9.Valid model_relativeHlawka330Band3Box0170 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0170_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0170_10_valid : leaf_relativeHlawka330Band3Box0170_10.Valid model_relativeHlawka330Band3Box0170 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0170) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0170_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0170 : tree_relativeHlawka330Band3Box0170.Valid model_relativeHlawka330Band3Box0170 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0170_0_valid,leaf_relativeHlawka330Band3Box0170_1_valid⟩,leaf_relativeHlawka330Band3Box0170_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0170_3_valid,leaf_relativeHlawka330Band3Box0170_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0170_5_valid⟩,leaf_relativeHlawka330Band3Box0170_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0170_7_valid,leaf_relativeHlawka330Band3Box0170_8_valid⟩,leaf_relativeHlawka330Band3Box0170_9_valid⟩,leaf_relativeHlawka330Band3Box0170_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0170 (p : ℝ) (hpa : (553/160 : ℝ)≤p) (hpb : p≤(1107/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4795433807/3815700000 : ℝ) (6722619783/3179750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0170.orders model_relativeHlawka330Band3Box0170.signs := by
    simpa only [model_relativeHlawka330Band3Box0170,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0170.orders model_relativeHlawka330Band3Box0170.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0170.orders model_relativeHlawka330Band3Box0170.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0170.caps j).Valid (553/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0170_0_valid
    · exact cap_relativeHlawka330Band3Box0170_1_valid
    · exact cap_relativeHlawka330Band3Box0170_2_valid
    · exact cap_relativeHlawka330Band3Box0170_3_valid
    · exact cap_relativeHlawka330Band3Box0170_4_valid
    · exact cap_relativeHlawka330Band3Box0170_5_valid
    · exact cap_relativeHlawka330Band3Box0170_6_valid
    · exact cap_relativeHlawka330Band3Box0170_7_valid
  have hExtra : model_relativeHlawka330Band3Box0170.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0170.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0170,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0170.signs i (model_relativeHlawka330Band3Box0170.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0170 p (553/160 : ℝ) (1107/320:ℚ) (1107/787:ℚ) supportGridRelative1107d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1107d320n64,support_relativeHlawka330Band3Box0170,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0170 valid_relativeHlawka330Band3Box0170
private def model_relativeHlawka330Band3Box0171 : ChartReplay 64 89 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1107d320n64 (by decide) (1107/787:ℚ) 676618616539555701813460714290663035501333614836772153181484584019593408777892181994930895320778181451963168962430407777629450734848552307755049863477199995858708002547547334089777948178106039143571663815116398427361277007344921873668407309336131680348809145078816422623324995432290479125152007910874355940572322472283763394954719949525190044457039022297440758897742228103761529547940954138934384190991925486304869884725972747603126838540141112038004087210601822072619045073365894454440922368218898899493861381061562032728348883897318262023943905899496397948880477517384406999620041345822338063691104018945347101972387169501167800897316397519596420345014288137134946735228174432274109747916715724913781887461327055694077105663022604486131238164481088971133921704052659700263887130356629640005434119858537103064945482973023171959456696440300935076268971136805560025264460664765832605989346564589051989182779886648852830919112675707518264128548325972929344787811738462787493593385034806334907743533132649861869833994844134249186368444567664477698685582630098323311279767559114709626226566389843476844056937661300583048003997473706869025619415967035647019300925776340587078799264154759348327101881869872592357214257057253307221524785369651047165472481624130018648215597305876933113225592749602561976988073620509622867611456843429766391357228884039733498910041274526616146017349973112884448959766680884026620901710003088889507221081464819047047635563256391529386567647041740220477462150861183712958585889699872095491701380465837191802883646263324336222995938874132819275443220692886156463617071710390526183989394648795371268791000740936503994483489855620978936415147991582435102702949990844113042520057869738907168023702066306800517132318204628473851480125984703763432774939779512736927717655972437975867444655346693535946970155467601051392833719294643643225420852177927191514287455830866465486163449160305312266251981742826088764689532374150205442064957511557986347623756661866865447888225874791403972291850391852104860687872535489925471080032689864884165457632860769676131910198810722437364867447317863909092872574291724252985600156455001422604683585270409710243379017741026977074551617680126168575984108056820607178916527113985964005414407035555852250765544766176143087328394872054983973547795757410561912 j.val
  caps := ![cap_relativeHlawka330Band3Box0170_0,cap_relativeHlawka330Band3Box0170_3,cap_relativeHlawka330Band3Box0170_4,cap_relativeHlawka330Band3Box0170_7,cap_relativeHlawka330Band3Box0170_2,cap_relativeHlawka330Band3Box0170_5,cap_relativeHlawka330Band3Box0170_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0171_0 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3942253439610295855758470757308349430768388385459579140160616668661832972613368948981974429642219171337513680882019218550135370378920161293298473534360358170216966025166891538859622525368106179427494149972025127890085248632880953404959886270664960 (-2887567981755066874889577/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_1 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3939155261310556087436350009888915477780988118657046490501861077503085039998762756791129488888462070496291171782144488538481958601309835814093303266907500377506750563487680955097718682848931004062384295870978502691318357443822946936629699594817792 (-721324672652600397453627/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_2 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3941288504990450064240996176198050380189160531162839944653767012766386352252279656855942593207981732612392843968676415931921552569513415052086662840131554610119539980416012240736457250490789381183182624339085311723652241122861418598674480584069376 (-1443430589808895621757359/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_3 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3938588584271486445721291774293279209060013225351374537869515680444636627584394378280553624185619354540526797759674880177276640871838848100060499122811570346162008711176922213690347090814123875659537825068589607894490461850063386677436029670396160 (-2884883551386686082209439/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_4 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3941457210964988058690839709309245935870640188115440366231327923147711503507037638096170616439143833658977400209250337145725268985487771504271186976890252438852919522600337004595206229207132383096632709413351357610382132142214444956383377334927488 (-1443492362592649259917359/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_5 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3940941872427666191290069300005582495944167756920681456105517563194145100656968217460184563491588705805410579732735166960451864532196388452688549526208842205151810984888079110399488057162796244922422458692141166194618707694473468928456896206749824 (-2886607262866242342914439/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_6 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3940540567355918310536935551704928457675901317113971286673538464626436263338969499065659603788882174925022708367242496062303450092865459243910531708815330605283818324216199029631438705234741808048637348625539936680736466021967776712097692120387841 (-2886313364208178141129929/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_7 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3941316818004858128499151197175271420137093526670105863619168999528970924475811550524768802274435497444078092483401050454858804825595476837146592824226379639676675599928053037748401472035444883211924069791212110009312697631037979042272451294007552 (-2886881971755931511001711/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_8 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3941293375766617579228780610170987078215349239776013321868933601267956953331632184746507720591462002040170563159359825675927447058164940562403304142286935288611715900442147994120476408076687417840200334964460446144488381157422609847743800159899905 (-1443432383877662293960821/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_9 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3942108905188076780074936513289603703634213185612267557158698364308513304281890640681457923381905421094725445951504627800601387006433281592279358574000707175293094111372551058424184961233289809268503228940440786264883117041333780284465602302374018 (-721865529782930016044143/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_10 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3941457471434302344458117681699846075322989291488246279160985813289823776683989397804559370902312834722818804745011467286641904649680869221043900353467400997177203007774462359311096012588460873201108145960960629649491718136873798036710765049606274 (-1443492488113017456805821/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_11 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3941965126126867614223782643432128005481339590944864872128693684314576609199011857169374483566718097748743445246464358876845218601341067999634219590859465030482074056225883827205091018236785166598248480327556615807524721504370227057990376105029762 (-577471361133486349036713/127190000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0171_12 : ReplayLeaf 89 7 := (decodeReplayLeaf 16 3941019205766928902369496100281048052027874500642665903527253950488339580179180522950701985283772379544937588235127331173760467055550162001594093361429842611004483779011307118272439530284308215698944388894884965492670448139965630645426802281287942 (-2886663945925005282431991/635950000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0171 : ChartTree 89 7 :=
  .split 2 true
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0171_0)
              (.leaf leaf_relativeHlawka330Band3Box0171_1))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0171_2)
              (.leaf leaf_relativeHlawka330Band3Box0171_3)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0171_4)
              (.leaf leaf_relativeHlawka330Band3Box0171_5))
            (.leaf leaf_relativeHlawka330Band3Box0171_6)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0171_7)
          (.leaf leaf_relativeHlawka330Band3Box0171_8)))
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0171_9)
          (.leaf leaf_relativeHlawka330Band3Box0171_10))
        (.leaf leaf_relativeHlawka330Band3Box0171_11)))
    (.leaf leaf_relativeHlawka330Band3Box0171_12)

private def supportIndex_relativeHlawka330Band3Box0171 {n : ℕ} (start : ℕ) (h : start+n≤89)
    (j : Fin n) : Fin 89 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0171_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0171.support (supportIndex_relativeHlawka330Band3Box0171 0 (by decide) j)).witness).Valid supportGridRelative1107d320n64 (1107/787:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0171_through89 : ∀ j : Fin 25, ((model_relativeHlawka330Band3Box0171.support (supportIndex_relativeHlawka330Band3Box0171 64 (by decide) j)).witness).Valid supportGridRelative1107d320n64 (1107/787:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0171 : ∀ j, ((model_relativeHlawka330Band3Box0171.support j).witness).Valid supportGridRelative1107d320n64 (1107/787:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0171 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0171_through64 a
    rwa [hEq] at hValid
  by_cases ht89 : j.val<89
  · let a : Fin 25 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0171 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0171_through89 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0171_0_valid : leaf_relativeHlawka330Band3Box0171_0.Valid model_relativeHlawka330Band3Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0171_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_1_valid : leaf_relativeHlawka330Band3Box0171_1.Valid model_relativeHlawka330Band3Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0171_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_2_valid : leaf_relativeHlawka330Band3Box0171_2.Valid model_relativeHlawka330Band3Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0171_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_3_valid : leaf_relativeHlawka330Band3Box0171_3.Valid model_relativeHlawka330Band3Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0171_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_4_valid : leaf_relativeHlawka330Band3Box0171_4.Valid model_relativeHlawka330Band3Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0171_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_5_valid : leaf_relativeHlawka330Band3Box0171_5.Valid model_relativeHlawka330Band3Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0171_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_6_valid : leaf_relativeHlawka330Band3Box0171_6.Valid model_relativeHlawka330Band3Box0171 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0171_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_7_valid : leaf_relativeHlawka330Band3Box0171_7.Valid model_relativeHlawka330Band3Box0171 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band3Box0171_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_8_valid : leaf_relativeHlawka330Band3Box0171_8.Valid model_relativeHlawka330Band3Box0171 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0171_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_9_valid : leaf_relativeHlawka330Band3Box0171_9.Valid model_relativeHlawka330Band3Box0171 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0171_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_10_valid : leaf_relativeHlawka330Band3Box0171_10.Valid model_relativeHlawka330Band3Box0171 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0171_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_11_valid : leaf_relativeHlawka330Band3Box0171_11.Valid model_relativeHlawka330Band3Box0171 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0171_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0171_12_valid : leaf_relativeHlawka330Band3Box0171_12.Valid model_relativeHlawka330Band3Box0171 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0171) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band3Box0171_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0171 : tree_relativeHlawka330Band3Box0171.Valid model_relativeHlawka330Band3Box0171 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0171_0_valid,leaf_relativeHlawka330Band3Box0171_1_valid⟩,⟨leaf_relativeHlawka330Band3Box0171_2_valid,leaf_relativeHlawka330Band3Box0171_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0171_4_valid,leaf_relativeHlawka330Band3Box0171_5_valid⟩,leaf_relativeHlawka330Band3Box0171_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0171_7_valid,leaf_relativeHlawka330Band3Box0171_8_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0171_9_valid,leaf_relativeHlawka330Band3Box0171_10_valid⟩,leaf_relativeHlawka330Band3Box0171_11_valid⟩⟩,leaf_relativeHlawka330Band3Box0171_12_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0171 (p : ℝ) (hpa : (553/160 : ℝ)≤p) (hpb : p≤(1107/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4795433807/3815700000 : ℝ) (6722619783/3179750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0171.orders model_relativeHlawka330Band3Box0171.signs := by
    simpa only [model_relativeHlawka330Band3Box0171,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0171.orders model_relativeHlawka330Band3Box0171.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0171.orders model_relativeHlawka330Band3Box0171.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0171.caps j).Valid (553/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0170_0_valid
    · exact cap_relativeHlawka330Band3Box0170_3_valid
    · exact cap_relativeHlawka330Band3Box0170_4_valid
    · exact cap_relativeHlawka330Band3Box0170_7_valid
    · exact cap_relativeHlawka330Band3Box0170_2_valid
    · exact cap_relativeHlawka330Band3Box0170_5_valid
    · exact cap_relativeHlawka330Band3Box0170_6_valid
  have hExtra : model_relativeHlawka330Band3Box0171.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0171.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0171,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0171.signs i (model_relativeHlawka330Band3Box0171.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0171 p (553/160 : ℝ) (1107/320:ℚ) (1107/787:ℚ) supportGridRelative1107d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1107d320n64,support_relativeHlawka330Band3Box0171,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0171 valid_relativeHlawka330Band3Box0171
private def model_relativeHlawka330Band3Box0172 : ChartReplay 64 62 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1107d320n64 (by decide) (1107/787:ℚ) 355076103588052456390697682457369193835646563339048225699508651230743723460560292708237800199072681634090497227960666281161743875976516891595725207743194028521866215972112542541188960622789032222686099346257962906591478231308001205217376734892352232692622286093160034602864369726572698548039403263090696049663241412588530511317144743291555274113984442407015219745802834314788454674557805154899541612776175133744439179367985012064047765613249274575131303557313378958302627177716504478000577059916883230023646136543799791047190151138877440382071584823235716426754086754770702567491028576326431366678307044212141231555307238336998551613359253421880206054038795096566661262982047128299133191055176636337521185333153718037887429142467071047394785134053539000728267897224121891316543410866237820249901139902398691572285789032617268121882751384496109258347579342409885628822365059946696377301619877521335546737949678479667775114280548522438353350932834103251913034320574554497911689838206981110662598227561528160803666595535508878602227477264719162463622595361540156843940161124630458476998635799231866800216787067227624885948719452270220228158222561461573019629800110360032032800579833908351716529846525912808927356180790349723388110896560051292036274746716505826291583913594010402449189096420414961397841818448479532530836434497746904724812563908443765336289357997291602436556492638433904343952608251808048721928540201846159029027391695167179208987215471745649994493555010973432028632810040805032111375977735015998884431364279877568909979909498579314039585656371473279113859328222764705795451654319751464305417 j.val
  caps := ![cap_relativeHlawka330Band3Box0170_0,cap_relativeHlawka330Band3Box0170_1,cap_relativeHlawka330Band3Box0170_3,cap_relativeHlawka330Band3Box0170_2,cap_relativeHlawka330Band3Box0170_4,cap_relativeHlawka330Band3Box0170_5,cap_relativeHlawka330Band3Box0170_7,cap_relativeHlawka330Band3Box0170_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0172_0 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3942181680314347735843393221074617283018465989279385324910629903134926584276980911272446080695735081463343242032079080834764702097225141574837648334759196737146449449472730842965736032541484924138365001421289572465249503078907236295854907920355584 (-2887515405411897388214577/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0172_1 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3937415300247545356181619452076460458485679329856098947262456694028625603394556307324207839441436110177349946202812293602525520649496028816076369938084331583397428618340264908284606289943841787671931978275928038635681926186102514303464808327287040 (-721006050789241562771127/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0172_2 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3942157769231342821272510854211553674342445794476870061975303002645191398543632834597700642182844951912471165834647368159425825049681293609857866557500966343786157358350186563328106801862760240423509281217408595889938386998578935370358529816137984 (-721874479549547580188697/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0172_3 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3941867814791237919485540622807836426151655020005462500017647259612566113291327143580692030478909674483135484245235764896028116958682586527159237001202687816274712398723230230058926305519231993151490403345771223791571618027085454249367929312239746 (-288728548806579291803979/63595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0172_4 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3941693352444865292393512099715257277045245071007940817948180853259383173866364385800865616282475059122824857198388525739858002071192407794266913755812996099839550825032065601132242523894808664087887340526318864751644843105595959149612666157666563 (-2887157725845094234046991/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0172_5 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3941766518275107636515814096551337795045690618305871958076559906813561101555468320672639414821524405601018122427111441782463350644601233263177431177624320188013457153017695619199729786338155015977376369693508268098685168715014732634195514030309504 (-1443605671407797029067359/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0172_6 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3938600070968224861436424609603325708642325437153322503678902150704549749899708482837579585374012147796807415893957361028373405114442207378642132647040361146483815344492184440306345177953435677578404452164407524290446194884560075445641015790325888 (-1442446003594486036463181/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0172_7 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3941837261740731471235461347586211976855355941991748700871152836821985414938999181263713000392234390268842836671803080349805398805170140120903915696115212474796583183872324909018367510041719017106375873885243649584705803065297953894786204354752640 (-1443631579694802798340821/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0172_8 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3941260843149326372412145054970369902912416642582697266450922389064130255242091676547742676290568292952450902628699298614708430901009055940001713248025151421568238635232413822263187970071345698156824039886604749503105596321709174259699795455221888 (-1443420464334362763916713/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0172_9 : ReplayLeaf 62 8 := (decodeReplayLeaf 16 3941626411831222740640995802646302680494747168448407510531646382604190481820540780837930989521063462389987464770389497940355561157953474925852036169764579557284361000944942715976613533484670676708273978708655422189132612598792703794092838577639687 (-2887108693790027590271991/635950000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0172 : ChartTree 62 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0172_0)
              (.leaf leaf_relativeHlawka330Band3Box0172_1))
            (.leaf leaf_relativeHlawka330Band3Box0172_2))
          (.leaf leaf_relativeHlawka330Band3Box0172_3))
        (.leaf leaf_relativeHlawka330Band3Box0172_4))
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0172_5)
            (.leaf leaf_relativeHlawka330Band3Box0172_6))
          (.leaf leaf_relativeHlawka330Band3Box0172_7))
        (.leaf leaf_relativeHlawka330Band3Box0172_8)))
    (.leaf leaf_relativeHlawka330Band3Box0172_9)

private theorem support_relativeHlawka330Band3Box0172 : ∀ j, ((model_relativeHlawka330Band3Box0172.support j).witness).Valid supportGridRelative1107d320n64 (1107/787:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0172_0_valid : leaf_relativeHlawka330Band3Box0172_0.Valid model_relativeHlawka330Band3Box0172 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0172) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0172_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0172_1_valid : leaf_relativeHlawka330Band3Box0172_1.Valid model_relativeHlawka330Band3Box0172 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0172) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0172_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0172_2_valid : leaf_relativeHlawka330Band3Box0172_2.Valid model_relativeHlawka330Band3Box0172 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0172) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0172_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0172_3_valid : leaf_relativeHlawka330Band3Box0172_3.Valid model_relativeHlawka330Band3Box0172 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0172) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0172_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0172_4_valid : leaf_relativeHlawka330Band3Box0172_4.Valid model_relativeHlawka330Band3Box0172 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0172) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0172_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0172_5_valid : leaf_relativeHlawka330Band3Box0172_5.Valid model_relativeHlawka330Band3Box0172 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0172) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0172_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0172_6_valid : leaf_relativeHlawka330Band3Box0172_6.Valid model_relativeHlawka330Band3Box0172 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0172) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0172_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0172_7_valid : leaf_relativeHlawka330Band3Box0172_7.Valid model_relativeHlawka330Band3Box0172 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0172) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0172_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0172_8_valid : leaf_relativeHlawka330Band3Box0172_8.Valid model_relativeHlawka330Band3Box0172 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0172) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0172_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0172_9_valid : leaf_relativeHlawka330Band3Box0172_9.Valid model_relativeHlawka330Band3Box0172 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0172) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0172_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0172 : tree_relativeHlawka330Band3Box0172.Valid model_relativeHlawka330Band3Box0172 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0172_0_valid,leaf_relativeHlawka330Band3Box0172_1_valid⟩,leaf_relativeHlawka330Band3Box0172_2_valid⟩,leaf_relativeHlawka330Band3Box0172_3_valid⟩,leaf_relativeHlawka330Band3Box0172_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0172_5_valid,leaf_relativeHlawka330Band3Box0172_6_valid⟩,leaf_relativeHlawka330Band3Box0172_7_valid⟩,leaf_relativeHlawka330Band3Box0172_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0172_9_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0172 (p : ℝ) (hpa : (553/160 : ℝ)≤p) (hpb : p≤(1107/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4795433807/3815700000 : ℝ) (6722619783/3179750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0172.orders model_relativeHlawka330Band3Box0172.signs := by
    simpa only [model_relativeHlawka330Band3Box0172,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0172.orders model_relativeHlawka330Band3Box0172.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0172.orders model_relativeHlawka330Band3Box0172.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0172.caps j).Valid (553/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0170_0_valid
    · exact cap_relativeHlawka330Band3Box0170_1_valid
    · exact cap_relativeHlawka330Band3Box0170_3_valid
    · exact cap_relativeHlawka330Band3Box0170_2_valid
    · exact cap_relativeHlawka330Band3Box0170_4_valid
    · exact cap_relativeHlawka330Band3Box0170_5_valid
    · exact cap_relativeHlawka330Band3Box0170_7_valid
    · exact cap_relativeHlawka330Band3Box0170_6_valid
  have hExtra : model_relativeHlawka330Band3Box0172.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0172.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0172,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0172.signs i (model_relativeHlawka330Band3Box0172.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0172 p (553/160 : ℝ) (1107/320:ℚ) (1107/787:ℚ) supportGridRelative1107d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1107d320n64,support_relativeHlawka330Band3Box0172,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0172 valid_relativeHlawka330Band3Box0172
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (553/160 : ℝ)≤p) (hb : p≤(1107/320 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (4795433807/3815700000 : ℝ) (6722619783/3179750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0170 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0171 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0172 p ha hb X h he ht

#print axioms solution
