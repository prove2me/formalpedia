-- Prove2me | solution 1 for Hlawka330.b1r15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:48:26.664986+00:00
-- url     : https://prove2.me/submissions/84a3fdbc-c2c8-4de0-9ecc-a8a67197c7f4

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

def gridExponentsRelative27d8n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222767677772, 10222767677775), (10446983114162, 10446983114165), (10672633567948, 10672633567951),
  (10899706599161, 10899706599164), (11128190057612, 11128190057615), (11358072072033, 11358072072036), (11589341039764, 11589341039767),
  (11821985616969, 11821985616972), (12055994709334, 12055994709337), (12291357463227, 12291357463230), (12528063257285, 12528063257288),
  (12766101694402, 12766101694405), (13005462594100, 13005462594103), (13246135985249, 13246135985252), (13488112099129, 13488112099132),
  (13731381362802, 13731381362805), (13975934392784, 13975934392787), (14221761988995, 14221761988998), (14468855128978, 14468855128981),
  (14717204962364, 14717204962367), (14966802805575, 14966802805578), (15217640136749, 15217640136752), (15469708590881, 15469708590884),
  (15722999955157, 15722999955160), (15977506164489, 15977506164492), (16233219297218, 16233219297221), (16490131570998, 16490131571001),
  (16748235338835, 16748235338838), (17007523085287, 17007523085290), (17267987422805, 17267987422808), (17529621088217, 17529621088220),
  (17792416939346, 17792416939349), (18056367951745, 18056367951748), (18321467215570, 18321467215573), (18587707932549, 18587707932552),
  (18855083413074, 18855083413077), (19123587073388, 19123587073391), (19393212432883, 19393212432886), (19663953111480, 19663953111483),
  (19935802827110, 19935802827113), (20208755393277, 20208755393280), (20482804716708, 20482804716711), (20757944795076, 20757944795079),
  (21034169714808, 21034169714811), (21311473648960, 21311473648963), (21589850855161, 21589850855164), (21869295673630, 21869295673633),
  (22149802525249, 22149802525252), (22431365909706, 22431365909709), (22713980403692, 22713980403695), (22997640659153, 22997640659156),
  (23282341401604, 23282341401607), (23568077428485, 23568077428488), (23854843607577, 23854843607580), (24142634875459, 24142634875462),
  (24431446236017, 24431446236020), (24721272758990, 24721272758993), (25012109578571, 25012109578574), (25303951892036, 25303951892039),
  (25596794958422, 25596794958425), (25890634097239, 25890634097242), (26185464687222, 26185464687225), (26481282165114, 26481282165117),
  (26778082024488, 26778082024491)
]

def supportGridRelative27d8n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative27d8n64[i.val]!⟩

theorem supportGridValidRelative27d8n64 : supportGridRelative27d8n64.Valid (27/19:ℚ) (27/19:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0150_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0150_0_valid : cap_relativeHlawka330Band1Box0150_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0150_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0150_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0150_1_valid : cap_relativeHlawka330Band1Box0150_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0150_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0150_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(112521/50000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0150_2_valid : cap_relativeHlawka330Band1Box0150_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0150_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0150_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0150_3_valid : cap_relativeHlawka330Band1Box0150_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0150_3) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0150_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0150_4_valid : cap_relativeHlawka330Band1Box0150_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0150_4) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0150_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954061506579/10000000000000:ℚ),(32229/1562500:ℚ),(32229/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0150_5_valid : cap_relativeHlawka330Band1Box0150_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0150_5) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0150 : ChartReplay 64 68 6 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n64 (by decide) (27/19:ℚ) 74956785413014905832697529376387160022429874292272527839141531853728362537360772634160239642098089011584203177287317132355098551762130673096958843742415227076115547566821572074910583140642281613834989315764754025104564069465752700394917747889694650688650038782293905678861293606313387425882263997404239259246240858192301070558005749699239103012305036701486146794394798200462339395619719879601950925180048657668733055255047553502004615231620546212004997842146826925496020343713557932521479681419604418329143732413434898851016377054038865470352836908774431101424023877886743769403109473654582223266477129791636624961079776996380366241856724419267099466785359217223992180927603288939633374596648217976430320604617343134539718824583284934484010421339087430062048567601139432673195810441466405898637174007391158828981517559391551462549882978683349447127727247932890408448993537241139450888204345732639848429466452105614083478496937461214964942710847824951619977484553540768928643256308102387821911167643154322970322769313878362534883301925394436426067455359795100449123061670358162621839470441894318278018787861606084739448277702037746103375630259964387915580388214577640100881202878101269612108268283553989150508376807318511985681483722796039592205394996158102750967601909727102637969526014734515095449985103403001215664649098195396807744313374924345339622549553270812307872268064488338918325969368947225271188748738487658236319922596422874429019064224733831438781623454873104201449267418508122432329213621677206868281834587435063640484531159231969176441410383463262510089336814967784707236098685711526793761833694819797787998182422751517777018539354144871763523871773099904888115583361069590908248028458879568138466143067650379194542900931229575200992362490682647 j.val
  caps := ![cap_relativeHlawka330Band1Box0150_0,cap_relativeHlawka330Band1Box0150_1,cap_relativeHlawka330Band1Box0150_2,cap_relativeHlawka330Band1Box0150_3,cap_relativeHlawka330Band1Box0150_4,cap_relativeHlawka330Band1Box0150_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0150_0 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3735539287913048691496560671939597867661896228675277702095039416154124457071086296224416553950273083281330954811169510205644849775090172982072565689025319620732339782866257930888009101713322496278531224502694542234409332291143188226257704179327107 (-537808943890792383/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_1 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3735539001396803528671381106147161809851045393058867482027023040251180071678654002317187160856660805179732268391186968891044172126891187690352043816344226961137951654502113864317925617115366740083714465142355999797401516541138328085519176290615425 (-5378088998288679/1250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_2 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3736049521251820305160608574446612013985235621317021112796694117765557202336230789332212224779324895004783323693894619103810235670732870135097757217717432684207259368889546498969327467458809373693786908526285726177821228972349400489491626699346049 (-1075764807131108181/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_3 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3723311868540618051907186196702610826958928627670538365018500522757481274854520065477226831183084908599210480375509501178624317392174972785852996158555302607106347821341952622283420968890327278405392372393738058738049792933285211767427259253444737 (-21441942250990161/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_4 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3735915613977604244477234954630345068962173376910761230473170339849733870152395610860367966092055343864962610697721866170312885385971408585386866682960678442281497661147999369071536639507280577794690639760087504258476892026537978149446321816133763 (-134465781978898581/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_5 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3735915275367496023080523352061584010755630774370936636587362470190156897514144818451040660523852053807160350512187503978801412068543501937581908905658893964475451475018234345515934306553802004289683070021639982585376025153471321220450944364212353 (-537863078525019099/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_6 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3724060587583090437305210895849129988965363907179447219766098887908523464888592816715285277321097501773518879884760001070372413502661676108510485875561415833861987890061794399525559305765961880172751413657099213787106233492093619120779395424952449 (-536156346548009793/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_7 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3737274430293754434004547889330478163704953886522353885956443421256244389360507989281511258337318166673752591858915449476789139526117578349595811640063948970463972608092891790567213847708738832929378151312517254857090821911590077811454754623705216 (-1076117504412569781/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_8 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3735971406504616269278385918219915893998860898107086039521806312417553097113388347782556538861032536068204709882910038599313737885928183143363774262079992435573290419494562011863336891743578190675121321291223654380292595418723902612157116579315973 (-1075742328875678211/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_9 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3735188071090341318270727944701253233945670108698950593675093357551085883359898884727343590116075402712052881636942972599263578631817104655023697830191658732609891239121028659227884493353031296883694050977696138325115005589675530106341813337456901 (-1075516761067408491/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_10 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3733476891886503706201607077874071370463185287674322822588810230819606195149761877983720220138255020128284339128984963117980322948568783155095159267509203594580084691611705549699653039153044639798741014022827164701188802636388046302936287536480517 (-43000961011147689/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_11 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3736451581684578187028276942836677886255395552568610377996301560402597258325692558158599209713710339203826378678673300535111595549242396939449168436753407165398583656646833245203676655396936619121409201250674324629266309064300288593511231816990979 (-537940281971012649/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_12 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3736584811738578804710610058046105598538865235866680011294888862428481896138249091223511838484167910666754963365241221343230539706995123832116122483968259092773165464142371218181772421933752852777504003853260059724050751546536548980030943663886464 (-1075918933301665287/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_13 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3736988721503464499355353277573460287139186074214365629031915727349847953911115434832097030127993806029318115278584434572026140798798291768937182111365816856884956088192830489233273289610052898247926521385750905525738507162475204988967591103430917 (-1076035254472612161/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_14 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3733021982229979644657858324880032440558740346246561905926884622253127271574377444152798756432085974547162419212873869720593440980633943948695340501326119744042318933647890991908378466498803255605290678816282539451825699971648494304656075648401669 (-1074893060820742317/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0150_15 : ReplayLeaf 68 6 := (decodeReplayLeaf 16 3735987269085826399549970668990640127084295023666285990631787526404436769623239831985377902886568265999293898019094773011468220024223517910770219909509747843090592808254965137904194935906025153619828652639818511884094633252144830305358218357375235 (-336170901188907/78125000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0150 : ChartTree 68 6 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band1Box0150_0)
            (.leaf leaf_relativeHlawka330Band1Box0150_1))
          (.leaf leaf_relativeHlawka330Band1Box0150_2))
        (.leaf leaf_relativeHlawka330Band1Box0150_3))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0150_4)
          (.leaf leaf_relativeHlawka330Band1Box0150_5))
        (.leaf leaf_relativeHlawka330Band1Box0150_6)))
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0150_7)
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band1Box0150_8)
              (.leaf leaf_relativeHlawka330Band1Box0150_9))
            (.leaf leaf_relativeHlawka330Band1Box0150_10)))
        (.leaf leaf_relativeHlawka330Band1Box0150_11))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0150_12)
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0150_13)
            (.leaf leaf_relativeHlawka330Band1Box0150_14)))
        (.leaf leaf_relativeHlawka330Band1Box0150_15)))

private def supportIndex_relativeHlawka330Band1Box0150 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0150_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0150.support (supportIndex_relativeHlawka330Band1Box0150 0 (by decide) j)).witness).Valid supportGridRelative27d8n64 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0150_through68 : ∀ j : Fin 4, ((model_relativeHlawka330Band1Box0150.support (supportIndex_relativeHlawka330Band1Box0150 64 (by decide) j)).witness).Valid supportGridRelative27d8n64 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0150 : ∀ j, ((model_relativeHlawka330Band1Box0150.support j).witness).Valid supportGridRelative27d8n64 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0150 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0150_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0150 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0150_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0150_0_valid : leaf_relativeHlawka330Band1Box0150_0.Valid model_relativeHlawka330Band1Box0150 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0150_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_1_valid : leaf_relativeHlawka330Band1Box0150_1.Valid model_relativeHlawka330Band1Box0150 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0150_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_2_valid : leaf_relativeHlawka330Band1Box0150_2.Valid model_relativeHlawka330Band1Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0150_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_3_valid : leaf_relativeHlawka330Band1Box0150_3.Valid model_relativeHlawka330Band1Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0150_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_4_valid : leaf_relativeHlawka330Band1Box0150_4.Valid model_relativeHlawka330Band1Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0150_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_5_valid : leaf_relativeHlawka330Band1Box0150_5.Valid model_relativeHlawka330Band1Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0150_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_6_valid : leaf_relativeHlawka330Band1Box0150_6.Valid model_relativeHlawka330Band1Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0150_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_7_valid : leaf_relativeHlawka330Band1Box0150_7.Valid model_relativeHlawka330Band1Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0150_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_8_valid : leaf_relativeHlawka330Band1Box0150_8.Valid model_relativeHlawka330Band1Box0150 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0150_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_9_valid : leaf_relativeHlawka330Band1Box0150_9.Valid model_relativeHlawka330Band1Box0150 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0150_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_10_valid : leaf_relativeHlawka330Band1Box0150_10.Valid model_relativeHlawka330Band1Box0150 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0150_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_11_valid : leaf_relativeHlawka330Band1Box0150_11.Valid model_relativeHlawka330Band1Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0150_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_12_valid : leaf_relativeHlawka330Band1Box0150_12.Valid model_relativeHlawka330Band1Box0150 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0150_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_13_valid : leaf_relativeHlawka330Band1Box0150_13.Valid model_relativeHlawka330Band1Box0150 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0150_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_14_valid : leaf_relativeHlawka330Band1Box0150_14.Valid model_relativeHlawka330Band1Box0150 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0150_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0150_15_valid : leaf_relativeHlawka330Band1Box0150_15.Valid model_relativeHlawka330Band1Box0150 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0150) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0150_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0150 : tree_relativeHlawka330Band1Box0150.Valid model_relativeHlawka330Band1Box0150 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0150_0_valid,leaf_relativeHlawka330Band1Box0150_1_valid⟩,leaf_relativeHlawka330Band1Box0150_2_valid⟩,leaf_relativeHlawka330Band1Box0150_3_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0150_4_valid,leaf_relativeHlawka330Band1Box0150_5_valid⟩,leaf_relativeHlawka330Band1Box0150_6_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0150_7_valid,⟨⟨leaf_relativeHlawka330Band1Box0150_8_valid,leaf_relativeHlawka330Band1Box0150_9_valid⟩,leaf_relativeHlawka330Band1Box0150_10_valid⟩⟩,leaf_relativeHlawka330Band1Box0150_11_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0150_12_valid,⟨leaf_relativeHlawka330Band1Box0150_13_valid,leaf_relativeHlawka330Band1Box0150_14_valid⟩⟩,leaf_relativeHlawka330Band1Box0150_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0150 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0150.orders model_relativeHlawka330Band1Box0150.signs := by
    simpa only [model_relativeHlawka330Band1Box0150,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0150.orders model_relativeHlawka330Band1Box0150.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0150.orders model_relativeHlawka330Band1Box0150.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0150.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0150_0_valid
    · exact cap_relativeHlawka330Band1Box0150_1_valid
    · exact cap_relativeHlawka330Band1Box0150_2_valid
    · exact cap_relativeHlawka330Band1Box0150_3_valid
    · exact cap_relativeHlawka330Band1Box0150_4_valid
    · exact cap_relativeHlawka330Band1Box0150_5_valid
  have hExtra : model_relativeHlawka330Band1Box0150.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0150.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0150,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0150.signs i (model_relativeHlawka330Band1Box0150.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0150 p (67/20 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n64,support_relativeHlawka330Band1Box0150,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0150 valid_relativeHlawka330Band1Box0150
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(27/8 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0150 p ha hb X h he ht

#print axioms solution
