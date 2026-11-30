-- Prove2me | solution 1 for Hlawka330.b0r2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:54:23.38418+00:00
-- url     : https://prove2.me/submissions/fcc1b427-5151-47f0-8a89-04e9ce3279d8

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

def gridExponentsRelative1057d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224850529954, 10224850529957), (10451208110509, 10451208110512), (10679059778369, 10679059778372),
  (10908392874217, 10908392874220), (11139195031202, 11139195031205), (11371454164031, 11371454164034), (11605158458612, 11605158458615),
  (11840296362224, 11840296362227), (12076856574172, 12076856574175), (12314828036900, 12314828036903), (12554199927540, 12554199927543),
  (12794961649851, 12794961649854), (13037102826551, 13037102826554), (13280613291997, 13280613292000), (13525483085202, 13525483085205),
  (13771702443171, 13771702443174), (14019261794532, 14019261794535), (14268151753448, 14268151753451), (14518363113798, 14518363113801),
  (14769886843602, 14769886843605), (15022714079694, 15022714079697), (15276836122606, 15276836122609), (15532244431673, 15532244431676),
  (15788930620341, 15788930620344), (16046886451659, 16046886451662), (16306103833953, 16306103833956), (16566574816679, 16566574816682),
  (16828291586430, 16828291586433), (17091246463105, 17091246463108), (17355431896218, 17355431896221), (17620840461356, 17620840461359),
  (17887464856762, 17887464856765), (18155297900055, 18155297900058), (18424332525056, 18424332525059), (18694561778746, 18694561778749),
  (18965978818326, 18965978818329), (19238576908378, 19238576908381), (19512349418134, 19512349418137), (19787289818840, 19787289818843),
  (20063391681205, 20063391681208), (20340648672942, 20340648672945), (20619054556398, 20619054556401), (20898603186251, 20898603186254),
  (21179288507296, 21179288507299), (21461104552300, 21461104552303), (21744045439924, 21744045439927), (22028105372716, 22028105372719),
  (22313278635170, 22313278635173), (22599559591844, 22599559591847), (22886942685537, 22886942685540), (23175422435526, 23175422435529),
  (23464993435858, 23464993435861), (23755650353688, 23755650353691), (24047387927677, 24047387927680), (24340200966435, 24340200966438),
  (24634084347004, 24634084347007), (24929033013399, 24929033013402), (25225041975181, 25225041975184), (25522106306078, 25522106306081),
  (25820221142643, 25820221142646), (26119381682950, 26119381682953), (26419583185333, 26419583185336), (26720820967154, 26720820967157),
  (27023090403609, 27023090403612)
]

def supportGridRelative1057d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1057d320n64[i.val]!⟩

theorem supportGridValidRelative1057d320n64 : supportGridRelative1057d320n64.Valid (1057/737:ℚ) (1057/737:ℚ) := by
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
private def cap_relativeHlawka330Band0Box0020_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0020_0_valid : cap_relativeHlawka330Band0Box0020_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0020_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0020_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000121/1250000000000:ℚ),(25761/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0020_1_valid : cap_relativeHlawka330Band0Box0020_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0020_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(531341897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(531341897/5000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0020_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999494701887/2000000000000:ℚ),(455761/100000000:ℚ),(253623/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0020_2_valid : cap_relativeHlawka330Band0Box0020_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0020_2) (p:=(33/10:ℚ)) (caps:=![⟨(531341897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(531341897/5000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0020_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999494701887/2000000000000:ℚ),(455761/100000000:ℚ),(25759/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0020_3_valid : cap_relativeHlawka330Band0Box0020_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0020_3) (p:=(33/10:ℚ)) (caps:=![⟨(531341897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(531341897/5000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(531341897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0020_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994947403089/10000000000000:ℚ),(28483/6250000:ℚ),(28483/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0020_4_valid : cap_relativeHlawka330Band0Box0020_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0020_4) (p:=(33/10:ℚ)) (caps:=![⟨(531341897/5000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(531341897/5000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0020_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0020_5_valid : cap_relativeHlawka330Band0Box0020_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0020_5) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0020_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0020_6_valid : cap_relativeHlawka330Band0Box0020_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0020_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0020_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0020_7_valid : cap_relativeHlawka330Band0Box0020_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0020_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0020_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0020_8_valid : cap_relativeHlawka330Band0Box0020_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0020_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0020 : ChartReplay 64 176 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1057d320n64 (by decide) (1057/737:ℚ) 67600166961181778446985589984916470546726045070513811735716211610807449165718657858229444472837338844062747525519075203914735033632189500680678818989527963416197050538662339574068813541113843603824700426783563075230167731620251637920629516091581238460431679800308925450966870212046796371269575323469094640885469350383882569048732771362438963420798870297466046986125430994071930608420745432739519436713106972645663344788083169658682225930734109729413778091021700230418130207982114586553751565270775767744988420745181442621455507513425477320664835364068029614325328042205931264901060369504593951169880965419248610346916099204413837366807540812703730317902739432243314993387675210873685983114016552129023150292622384034360939782534392040900487409065748420108992694569778723704278029032692162821209039533769610328257178361865672191852951387923413641718320254532517017411109085887841741714783384717194240081906013030830358579865348442438143956022362607832612304362761628781629958528278041191477361721299087795005366315583079469482449588754279758931323085707885560134379274121493983277022656866754408416811553240774070841837114651118904317995188797567102013969312136761895305412601165818601068344979850848512326702563938543729717962160777545272318756544429879995788832779737162559162334360118124366406166105834428107156654803766076020124774013586524694598180853561956679226668991111157591260545745615833852547647640234026364566479365734044454427284165998394484833405798407757237758058460425880970956557344375247019273905411352593036944590860011618719014482087304784430096446181044806588354878532791879942119749759541722000684686126287067060588138415554231686805469175613706614417279150527531820390879328005202691628276109913432039127226932853931098067405646550292485766987442318838824581435254873782534968352762075903475352672247186568979669318212382018417100412524909685586751431770622241150332634967355537108221730814126860538847050770716599424855303931961323979750231034744758144572616501910519128647972544908401302132175687547431647256603485592960026110384363028872932681770844455903777238009456405922878812998394492545233750169995187026510280416712305679872039251153324391155741116822160946815341534661129638430301217814398682590730764544891734812092782637907270338726565002428747431114058577392033180515118889310530296813705757260508545688653822453248671608816669088782508380897345661463868396462919182920991343630100767815387547537843348763907403222401444801262266599404288787141244969439257057347385020085736093181364107850782449143421762325572964974530550235297222369947463991289793841686251440486450482920361902323501245327268049061601583706368420775013469908779224493176115747132511997318630091394978251858568183547667261026946896028851927583196796760363493903344701750430814202367742514442656717258440906010956360856407464103632524733447303325646904279983820609211579350535610314433630216193541518982418422759211039827964256130309427032877424598675521009665022388592384186485081481803694178645414775814273281414710244105070614434494536196765580276547753796688142091931444275490956845053105443952900962206453345792209187649490972882142664322662355481301322214611641508767440392899337038700675605503810747051509866135127102521531277667526019268069583271151457257497880047920287244747832259211115853417089923751909461769134039947018586100137111294689587195537268025914119815031871775026572833625916048370556609431936691687393802892980367508360119836930916034954979006753747562979465147158482409447531522099956351401634978794830749207616278077701887901986471482143136681142825004333191950934586564976191798814886548194296526257633230589398228959065221559812883057849137344084339679902817799106032276076196244143508121270587031271809191515277158166813218009384666634588517863013677137303804489728419865307375188694137610661066434901639681901238178954025525462159885762745440060637618533172717736856748624573792163679395137723614881292312091297869219938752109499005188056052197080733521285593753132317686668814238545813577984479376321884881151816098376038856564463662843450777353790730321008778499439828614423712894570634006594977313097736119930259430475946785610644155324421308170322231999597907684517365614851809918787714734758473855761575091768655484838148734723042779511609532296091537617561988003533368040236425750453323712699492684975058942808845026166216463095379791526023900638688402772183476361344345656948768902112742411979950501152972903099694391613124011245024429593057392673897329537459437390081088718294295936403788954454096797349319920167544 j.val
  caps := ![cap_relativeHlawka330Band0Box0020_0,cap_relativeHlawka330Band0Box0020_1,cap_relativeHlawka330Band0Box0020_2,cap_relativeHlawka330Band0Box0020_3,cap_relativeHlawka330Band0Box0020_4,cap_relativeHlawka330Band0Box0020_5,cap_relativeHlawka330Band0Box0020_6,cap_relativeHlawka330Band0Box0020_7,cap_relativeHlawka330Band0Box0020_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0020_0 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3642029241448576708208552699676307604713294420948234137130096040213403395597826549433539824681386569779096039068566871526908923850902086988631467247788130637892741873621503664497628038035733635580378664569526965477867448355450637791469377081737472 (-2097384883800414339/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_1 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641893927640065863199793782945120663748835662841703639709252363173533275889116618664012063850177291478671751946415364417771328800424976994540881543229794854078266278454501465249551428876575813104774619755142101524780085328652585240239732433256704 (-524326739998396281/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_2 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641931747784427764598106058198548144345156494044896142546632312823945736262396716259671930315395857553600520664651920015701714988595125066142967071246283564323451787198428074494097721962775815288276199122207675867262646339246908130838585455022209 (-1048664348981433201/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_3 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641799116809848680986435178187133503246070145415036287976938336935255206408973822465053360403944664006653188694183305124038109621603583478689171560126907083845215994846471933541153559392986256842487632151631186358568096511470779206437739888001155 (-419450468384767581/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_4 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641873637080521964515585860687879410701297132588718792695992041836297511677713596649037320259199132526861620967322951634714022661895059544658314365634664856429731904393383306390832206236229534357267448201758530833569871163947079040116514038014083 (-2097295256727734121/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_5 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641994494842118358472726385654089513956314278697085111252305914724446085879028199595417233251691057047667544055731259632864328388181055677489854624933167136884264292384594965381008967370285529505681007597981166555942978305018130901685284110500100 (-419472973163589447/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_6 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3642008794607445122473988177245712815792861132581884404472766844952021522808044630871291156482736704810271871532520014316148056660320919419929372325296954305795992910559554872519527285241878247684551699308360522025612974194830525081597036760039684 (-2097373097734489479/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_7 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3642011659769896221510844058761634810074454437570121693688946745826257923292867929441541377565873550702292175375540891280281407214089545747047511229378313209415594468033077351636957204574680720651555994620327603474000271186625069051989433017073924 (-2097374722795128807/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_8 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3642013561195887181336782536639431378378396179008819868258150553612466310493842363962599725335075022903259430393553680779266835870071965982025178512655117047984814833491857506062101616534436437906982687230329354421931484330835973519854359327965444 (-2097375810055910913/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_9 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3640360362461297988077828072028903993112629904893442067673122497234116301824658214522587374963289369946093621355190002598091014946255730375996714411000303268991776253068726273580000791667565845798895354973206496036225318903886177626166674214519040 (-419284758629581707/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_10 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3642037342044235492578454979499701341274570286549718331681316642895791410388924296469835989450871951098517521419031843438017202847634016868990989636538025907496341516574009481583921605543753467461665673406900927934200158898494761656750382258487552 (-2097389546024406981/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_11 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3640147741360456030011447552872077457275850862718572695763413416665889283929048814681334935548904257203137575491420197210959517132454738973604093876656524754239969836525290783737669551488640984855633252778411890146126807652666554729323174071271680 (-524075349327857889/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_12 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641403568109935284350586468705392564283720743351450166496072658513168912370500541707224154453935079227378036245282179746826147543467149192064951239090593327746529645075900026172664917322333202234701616214168159001107282323659005706031980885450881 (-2097024554981906067/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_13 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641908019029941630995445720761801087936429956857426674692256447319645633084084808792746947835537960284397876998644987465585183325985759228250370043486353230263157330676545992600159668458703905903223369266214921367876449165671486959254949758927106 (-419463023104277379/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_14 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641842719372976173078195073566513747932853360401108753083373752788879854949808950200757590338477241968475724994784519325817224976318493760561409311160162514953654432588803958674135462455619349223514157247538655322793954579981414012356430217249024 (-20972774534741463/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_15 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641057560673504649089400767133319858460745542932270284327841942124103414540178738983732393039349826070801952220093829379221363741221265615010111511915729970991061219551269207176626598155010534295223686432287176787597888675293050680531847027159168 (-2096825305927007643/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_16 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3640481272316756106827885354005839044645556404799756624214009472837429558589386626674784998712800438686985606025378271905499257004760482296952004881337394273707578784273029469291263245969842425998364305916065915737680574627354968465964026402295936 (-52412334806070837/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_17 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3642030413560489037044523105812944369196306831177532825772613058591739897510609884132284716836315685508200812810546009281019536552738073521335901957698104807723589749827439745002479461865448026993397009147952254857037432216448152144654594463944832 (-41947710789563103/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_18 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3642034034083950346121221029654227289751655872488180581083560591694829698305270813396629341957573998772142277446221616305003852293222437190285901256659706435692563980302489431024906226691121651350140298385108354435900915040177091798498662542377222 (-262173456873928149/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_19 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3640581162298592749743952365216206689085684020549670986560426921125418554274817272255207030246090690308222841011367085338725194112682540347590048515717161768154477166436930544708306162320872657856319700475541896716351587166768906151227533486620934 (-1048275503802505683/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_20 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641835243903670823819175211294249478950858311104852665559719237117699188754645710719712254345783953064096676183050895103501100795744184055120727527474996318667031563921867218287276398430207168070842370466136157506238730699390213504997167976951938 (-419454631420284657/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_21 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3641380881232704704503557073325236225596224117460593796009830502698928654127527521886035176739776446980227255467483404648484111416184827274782959842061902999631833529431001351900902774396161053169704622229030598061510615935528758949702449587667074 (-2097011521741374111/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_22 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3637393200226391722336183460077036960279860366717395276309950022340277988607494216893709528604372007194837984950316154434893196948974930586898088857858681137539853566296475194461131710512463023052632040168273341463691163830607984676682253882990722 (-104735752261346247/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0020_23 : ReplayLeaf 176 9 := (decodeReplayLeaf 16 3640270500548042074196946101118401082523000630375663793101233518460722202425478833877832631108762389927389826658096321600039897934787310630404047989422587851701084634437506619211184888346812620669242647756251292119113690193150465029531416894173314 (-262046505430834203/62500000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0020 : ChartTree 176 9 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band0Box0020_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band0Box0020_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band0Box0020_2)
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band0Box0020_3)
                        (.leaf leaf_relativeHlawka330Band0Box0020_4))
                      (.split 1 true
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band0Box0020_5)
                          (.leaf leaf_relativeHlawka330Band0Box0020_6))
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band0Box0020_7)
                          (.leaf leaf_relativeHlawka330Band0Box0020_8)))))))
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0020_9)
                (.leaf leaf_relativeHlawka330Band0Box0020_10)))
            (.split 1 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band0Box0020_11)
                (.split 0 false
                  (.leaf leaf_relativeHlawka330Band0Box0020_12)
                  (.leaf leaf_relativeHlawka330Band0Box0020_13)))
              (.leaf leaf_relativeHlawka330Band0Box0020_14)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0020_15)
              (.leaf leaf_relativeHlawka330Band0Box0020_16))
            (.leaf leaf_relativeHlawka330Band0Box0020_17)))
        (.leaf leaf_relativeHlawka330Band0Box0020_18))
      (.leaf leaf_relativeHlawka330Band0Box0020_19))
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0020_20)
          (.leaf leaf_relativeHlawka330Band0Box0020_21))
        (.leaf leaf_relativeHlawka330Band0Box0020_22))
      (.leaf leaf_relativeHlawka330Band0Box0020_23))

private def supportIndex_relativeHlawka330Band0Box0020 {n : ℕ} (start : ℕ) (h : start+n≤176)
    (j : Fin n) : Fin 176 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0020_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0020.support (supportIndex_relativeHlawka330Band0Box0020 0 (by decide) j)).witness).Valid supportGridRelative1057d320n64 (1057/737:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0020_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0020.support (supportIndex_relativeHlawka330Band0Box0020 64 (by decide) j)).witness).Valid supportGridRelative1057d320n64 (1057/737:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0020_through176 : ∀ j : Fin 48, ((model_relativeHlawka330Band0Box0020.support (supportIndex_relativeHlawka330Band0Box0020 128 (by decide) j)).witness).Valid supportGridRelative1057d320n64 (1057/737:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0020 : ∀ j, ((model_relativeHlawka330Band0Box0020.support j).witness).Valid supportGridRelative1057d320n64 (1057/737:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0020 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0020_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0020 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0020_through128 a
    rwa [hEq] at hValid
  by_cases ht176 : j.val<176
  · let a : Fin 48 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0020 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0020_through176 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0020_0_valid : leaf_relativeHlawka330Band0Box0020_0.Valid model_relativeHlawka330Band0Box0020 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0020_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_1_valid : leaf_relativeHlawka330Band0Box0020_1.Valid model_relativeHlawka330Band0Box0020 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0020_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_2_valid : leaf_relativeHlawka330Band0Box0020_2.Valid model_relativeHlawka330Band0Box0020 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0020_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_3_valid : leaf_relativeHlawka330Band0Box0020_3.Valid model_relativeHlawka330Band0Box0020 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0020_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_4_valid : leaf_relativeHlawka330Band0Box0020_4.Valid model_relativeHlawka330Band0Box0020 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0020_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_5_valid : leaf_relativeHlawka330Band0Box0020_5.Valid model_relativeHlawka330Band0Box0020 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0020_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_6_valid : leaf_relativeHlawka330Band0Box0020_6.Valid model_relativeHlawka330Band0Box0020 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0020_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_7_valid : leaf_relativeHlawka330Band0Box0020_7.Valid model_relativeHlawka330Band0Box0020 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band0Box0020_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_8_valid : leaf_relativeHlawka330Band0Box0020_8.Valid model_relativeHlawka330Band0Box0020 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0020_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_9_valid : leaf_relativeHlawka330Band0Box0020_9.Valid model_relativeHlawka330Band0Box0020 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0020_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_10_valid : leaf_relativeHlawka330Band0Box0020_10.Valid model_relativeHlawka330Band0Box0020 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0020_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_11_valid : leaf_relativeHlawka330Band0Box0020_11.Valid model_relativeHlawka330Band0Box0020 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0020_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_12_valid : leaf_relativeHlawka330Band0Box0020_12.Valid model_relativeHlawka330Band0Box0020 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0020_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_13_valid : leaf_relativeHlawka330Band0Box0020_13.Valid model_relativeHlawka330Band0Box0020 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0020_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_14_valid : leaf_relativeHlawka330Band0Box0020_14.Valid model_relativeHlawka330Band0Box0020 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0020_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_15_valid : leaf_relativeHlawka330Band0Box0020_15.Valid model_relativeHlawka330Band0Box0020 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0020_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_16_valid : leaf_relativeHlawka330Band0Box0020_16.Valid model_relativeHlawka330Band0Box0020 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0020_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_17_valid : leaf_relativeHlawka330Band0Box0020_17.Valid model_relativeHlawka330Band0Box0020 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0020_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_18_valid : leaf_relativeHlawka330Band0Box0020_18.Valid model_relativeHlawka330Band0Box0020 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0020_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_19_valid : leaf_relativeHlawka330Band0Box0020_19.Valid model_relativeHlawka330Band0Box0020 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0020_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_20_valid : leaf_relativeHlawka330Band0Box0020_20.Valid model_relativeHlawka330Band0Box0020 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0020_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_21_valid : leaf_relativeHlawka330Band0Box0020_21.Valid model_relativeHlawka330Band0Box0020 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0020_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_22_valid : leaf_relativeHlawka330Band0Box0020_22.Valid model_relativeHlawka330Band0Box0020 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0020_22 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0020_23_valid : leaf_relativeHlawka330Band0Box0020_23.Valid model_relativeHlawka330Band0Box0020 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0020) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0020_23 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0020 : tree_relativeHlawka330Band0Box0020.Valid model_relativeHlawka330Band0Box0020 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0020_0_valid,⟨leaf_relativeHlawka330Band0Box0020_1_valid,⟨leaf_relativeHlawka330Band0Box0020_2_valid,⟨⟨leaf_relativeHlawka330Band0Box0020_3_valid,leaf_relativeHlawka330Band0Box0020_4_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0020_5_valid,leaf_relativeHlawka330Band0Box0020_6_valid⟩,⟨leaf_relativeHlawka330Band0Box0020_7_valid,leaf_relativeHlawka330Band0Box0020_8_valid⟩⟩⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0020_9_valid,leaf_relativeHlawka330Band0Box0020_10_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0020_11_valid,⟨leaf_relativeHlawka330Band0Box0020_12_valid,leaf_relativeHlawka330Band0Box0020_13_valid⟩⟩,leaf_relativeHlawka330Band0Box0020_14_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0020_15_valid,leaf_relativeHlawka330Band0Box0020_16_valid⟩,leaf_relativeHlawka330Band0Box0020_17_valid⟩⟩,leaf_relativeHlawka330Band0Box0020_18_valid⟩,leaf_relativeHlawka330Band0Box0020_19_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0020_20_valid,leaf_relativeHlawka330Band0Box0020_21_valid⟩,leaf_relativeHlawka330Band0Box0020_22_valid⟩,leaf_relativeHlawka330Band0Box0020_23_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0020 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(1057/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0020.orders model_relativeHlawka330Band0Box0020.signs := by
    simpa only [model_relativeHlawka330Band0Box0020,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0020.orders model_relativeHlawka330Band0Box0020.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0020.orders model_relativeHlawka330Band0Box0020.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0020.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0020_0_valid
    · exact cap_relativeHlawka330Band0Box0020_1_valid
    · exact cap_relativeHlawka330Band0Box0020_2_valid
    · exact cap_relativeHlawka330Band0Box0020_3_valid
    · exact cap_relativeHlawka330Band0Box0020_4_valid
    · exact cap_relativeHlawka330Band0Box0020_5_valid
    · exact cap_relativeHlawka330Band0Box0020_6_valid
    · exact cap_relativeHlawka330Band0Box0020_7_valid
    · exact cap_relativeHlawka330Band0Box0020_8_valid
  have hExtra : model_relativeHlawka330Band0Box0020.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0020.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0020,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0020.signs i (model_relativeHlawka330Band0Box0020.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0020 p (33/10 : ℝ) (1057/320:ℚ) (1057/737:ℚ) supportGridRelative1057d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1057d320n64,support_relativeHlawka330Band0Box0020,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0020 valid_relativeHlawka330Band0Box0020
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(1057/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0020 p ha hb X h he ht

#print axioms solution
