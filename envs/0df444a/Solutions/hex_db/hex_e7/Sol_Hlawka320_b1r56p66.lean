-- Prove2me | solution 1 for Hlawka320.b1r56p66
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:55:20.255549+00:00
-- url     : https://prove2.me/submissions/8bcc39d7-bd15-49f0-9201-7900d5767dec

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

def gridExponentsRelative33d10n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112282486246, 10112282486249), (10224944051702, 10224944051705), (10337983045403, 10337983045406),
  (10451397836146, 10451397836149), (10565186812104, 10565186812107), (10679348380448, 10679348380451), (10793880966988, 10793880966991),
  (10908783015813, 10908783015816), (11024052988949, 11024052988952), (11139689366022, 11139689366025), (11255690643930, 11255690643933),
  (11372055336523, 11372055336526), (11488781974294, 11488781974297), (11605869104072, 11605869104075), (11723315288732, 11723315288735),
  (11841119106900, 11841119106903), (11959279152679, 11959279152682), (12077794035368, 12077794035371), (12196662379201, 12196662379204),
  (12315882823080, 12315882823083), (12435454020324, 12435454020327), (12555374638421, 12555374638424), (12675643358783, 12675643358786),
  (12796258876510, 12796258876513), (12917219900159, 12917219900162), (13038525151517, 13038525151520), (13160173365382, 13160173365385),
  (13282163289347, 13282163289350), (13404493683587, 13404493683590), (13527163320656, 13527163320659), (13650170985285, 13650170985288),
  (13773515474183, 13773515474186), (13897195595850, 13897195595853), (14021210170382, 14021210170385), (14145558029292, 14145558029295),
  (14270238015330, 14270238015333), (14395248982302, 14395248982305), (14520589794906, 14520589794909), (14646259328557, 14646259328560),
  (14772256469223, 14772256469226), (14898580113266, 14898580113269), (15025229167283, 15025229167286), (15152202547951, 15152202547954),
  (15279499181876, 15279499181879), (15407118005444, 15407118005447), (15535057964677, 15535057964680), (15663318015089, 15663318015092),
  (15791897121550, 15791897121553), (15920794258144, 15920794258147), (16050008408042, 16050008408045), (16179538563364, 16179538563367),
  (16309383725056, 16309383725059), (16439542902763, 16439542902766), (16570015114702, 16570015114705), (16700799387546, 16700799387549),
  (16831894756301, 16831894756304), (16963300264194, 16963300264197), (17095014962554, 17095014962557), (17227037910705, 17227037910708),
  (17359368175852, 17359368175855), (17492004832977, 17492004832980), (17624946964729, 17624946964732), (17758193661326, 17758193661329),
  (17891744020448, 17891744020451), (18025597147140, 18025597147143), (18159752153712, 18159752153715), (18294208159647, 18294208159650),
  (18428964291502, 18428964291505), (18564019682816, 18564019682819), (18699373474021, 18699373474024), (18835024812353, 18835024812356),
  (18970972851759, 18970972851762), (19107216752819, 19107216752822), (19243755682654, 19243755682657), (19380588814845, 19380588814848),
  (19517715329356, 19517715329359), (19655134412445, 19655134412448), (19792845256592, 19792845256595), (19930847060420, 19930847060423),
  (20069139028616, 20069139028619), (20207720371859, 20207720371862), (20346590306747, 20346590306750), (20485748055720, 20485748055723),
  (20625192846995, 20625192846998), (20764923914491, 20764923914494), (20904940497764, 20904940497767), (21045241841936, 21045241841939),
  (21185827197632, 21185827197635), (21326695820911, 21326695820914), (21467846973205, 21467846973208), (21609279921253, 21609279921256),
  (21750993937041, 21750993937044), (21892988297738, 21892988297741), (22035262285640, 22035262285643), (22177815188106, 22177815188109),
  (22320646297504, 22320646297507), (22463754911148, 22463754911151), (22607140331250, 22607140331253), (22750801864855, 22750801864858),
  (22894738823793, 22894738823796), (23038950524622, 23038950524625), (23183436288577, 23183436288580), (23328195441514, 23328195441517),
  (23473227313865, 23473227313868), (23618531240579, 23618531240582), (23764106561082, 23764106561085), (23909952619218, 23909952619221),
  (24056068763208, 24056068763211), (24202454345600, 24202454345603), (24349108723220, 24349108723223), (24496031257131, 24496031257134),
  (24643221312580, 24643221312583), (24790678258960, 24790678258963), (24938401469765, 24938401469768), (25086390322541, 25086390322544),
  (25234644198849, 25234644198852), (25383162484221, 25383162484224), (25531944568117, 25531944568120), (25680989843888, 25680989843891),
  (25830297708728, 25830297708731), (25979867563643, 25979867563646), (26129698813405, 26129698813408), (26279790866518, 26279790866521),
  (26430143135177, 26430143135180), (26580755035230, 26580755035233), (26731625986143, 26731625986146), (26882755410962, 26882755410965),
  (27034142736279, 27034142736282)
]

def supportGridRelative33d10n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative33d10n128[i.val]!⟩

theorem supportGridValidRelative33d10n128 : supportGridRelative33d10n128.Valid (33/23:ℚ) (33/23:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (263/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1173593981437/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1620738521469/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6173593981437/5000000000000 : ℝ) ^ (263/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6173593981437/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(263/80:ℚ)) ⟨6173593981437, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13967926484343/10000000000000 : ℝ) ^ (263/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13967926484343/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(263/80:ℚ)) ⟨13967926484343, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (263/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(408340481/341900000:ℚ),(382364577/170950000:ℚ),(71317/100000:ℚ),(1173593981437/5000000000000:ℚ),(1620738521469/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560660_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(63579/5000000:ℚ),(63579/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560660_0_valid : cap_relativeHlawka320Band1BoxCap560660_0.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560660_0) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560660_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(261309/100000000:ℚ),(63579/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560660_1_valid : cap_relativeHlawka320Band1BoxCap560660_1.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560660_1) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560660_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987371613229/5000000000000:ℚ),(2281851/100000000:ℚ),(254127/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560660_2_valid : cap_relativeHlawka320Band1BoxCap560660_2.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560660_2) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560660_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(63579/5000000:ℚ),(261309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560660_3_valid : cap_relativeHlawka320Band1BoxCap560660_3.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560660_3) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560660_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2493685805791/2500000000000:ℚ),(2281851/100000000:ℚ),(130557/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560660_4_valid : cap_relativeHlawka320Band1BoxCap560660_4.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560660_4) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560660_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974763175729/5000000000000:ℚ),(2280157/100000000:ℚ),(2280157/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560660_5_valid : cap_relativeHlawka320Band1BoxCap560660_5.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560660_5) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560660_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987371613229/5000000000000:ℚ),(254127/20000000:ℚ),(2281851/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560660_6_valid : cap_relativeHlawka320Band1BoxCap560660_6.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560660_6) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560660 : ChartReplay 128 78 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative33d10n128 (by decide) (33/23:ℚ) 1199241237689617545016729941458297649585447838132733906059529306988465094115347936706433907166931429676500254845445213493125040774011806798088649921243671078215704388638776909534492015555956773076281524966207414754457338228769224406379622989567545394384324644508557869930067730798890722538471723222906365285219061744536251350744192266343277842783705859309607907737908343498555345769976703436922223750334635800324785907153315793045527896174084320343854501973351464614240656367484146571244284863967602889791689390929489674510128217485064395069930791523889566194154832673244376708363968524078375506207059565001107502851721977214068775458147216961864509698126112647034969663735049996676734600068713754575894804174409596879188080320318805339351639585268343585767577457742564429555284526879065173520275403589712660254988871948089075570098449168559191405157540515477356767665314775610879994067669622096444075766711690173058570504943482924482806558650413581021927857589611580977172846939223313232824392151912807118823192091980627346270610603549547464496297406673081041620313230195745304972744518157052490461139991285564286028061532200583840161000189443181032406461021912920244082856873779396690548344710108367653563263517487649410638822359914208680096500951277583624289972847644609087057737381726970919025805922086739606440107842075532206001855971941542220828548653079695999621349667648458057468938943186621563926721488034847339383356721459124620465801272190578955292856222931559066937598642965141833508697679579634251325734368990579482054750214158712687088531529306541299616232816138519901203323868723202435424356048097919082033794470882474516385015292708258636172176622384784809833978789339446684756144544270096572102001899728341513524325797038443470623251842899383069266381132326333642624363954228935405735397372445713024271759411386343533752552607253308744304065724406588107877999366547484761267836865694767158543202767674467182075205907492712142514325157235967654330329347981743675229271685024058634920611935670166923465864 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560660_0,cap_relativeHlawka320Band1BoxCap560660_1,cap_relativeHlawka320Band1BoxCap560660_2,cap_relativeHlawka320Band1BoxCap560660_3,cap_relativeHlawka320Band1BoxCap560660_4,cap_relativeHlawka320Band1BoxCap560660_5,cap_relativeHlawka320Band1BoxCap560660_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560660_0 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3607553210512901528993029890270682154815282030672071880554576002608983751039042997018376094584495973104112182085889634139952704848042375829337300959315427473593471165310532264739126759155456663798822825723196637920134302696774958575674195588493568 (-3551538746737216396710189/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560660_1 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3615216868897722359326681529055887320420161737106413257217765300933459100440958352290744117227652984720154172745819390615718192546463946329434000762668731593514910157009817895677918279313993407986269226564929472874770149730600419093881168867475585 (-355908337975988816530047/85475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560660_2 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3616531223102009104447725981764384008944525870550085025580381791679460804858262333318452038331634768738260121621655946446619969926228070448161918669949433270740602123556491996321863277447644100285722267435521301652251007649157528416887542583996674 (-7120754640855043907240751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560660_3 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3616634212668679275617570951674930539237716650215390713489421457056757053650819203831652836450029079784660145732334181484390659130991468824313625399809880671362960358649253645693550687303341893165600747205315216152402985500268834893248494437478656 (-7120957594102742470560189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560660_4 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3616694563408683518163107195076289082678098401987376846890493397205554592155801013548122171050743829603179943076571313427528062481116930951969849322612372111971811015624722016733813107599438973723194706525476466663748514436776900108734645802184963 (-7121076443771993824346181/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560660_5 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3615540293644647694503363049484782461103396458650886424435955023416912154205386485968277982381604927191523862253744336661383390499901279608672740355056280680464333034533751670860400579022728079664248730278219672627547924744298679393498331250503939 (-7118803738482349585115751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560660_6 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3617013482036481163675504892804403049431992766757992751249584182927456435687072704388531944647033338895677515878317742390942579035146048554026696019175192184175713213375934304083319294988261761586775901602768994899896951062483148222000559932125443 (-3560852118471581482540281/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560660_7 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3616787420719047193387470352506658221720053426266545441800015394482436648135619419258787656764614806168057391186882655253391196449182410815387819007304438024373136632437863435857560370985277271383228087344450760466419059091558867848347001034977542 (-3560629616097039572333277/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560660_8 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3615502942345050949165184651938748944060967618685882802885244072058427795415806377880393210722231237717726995580708701228204867563496716757079791385011218932102756154235375527555381335062663025971988856202779883548733837335233171185912504129761542 (-3559365032248773936099279/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560660_9 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3615357470233302584260546269424211433403323818945323284337072568660056140482302780596977909547502704119546640759318172799634107893184276200582381512277987348118195270830727381498441328202436594492622516706474803705338299234403799164637445326188806 (-177961095025064541837603/42737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560660_10 : ReplayLeaf 78 7 := (decodeReplayLeaf 16 3615008102742723551029403315345280368997672915712188605312301982521249327515210082815919457178804577101406055474204499552729500860671716242672667587470501125287155042528904299910559335831744055955415352709825047654428789851975701310373034599723270 (-1779438930479124688146531/427375000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560660 : ChartTree 78 7 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560660_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band1BoxCap560660_1)
        (.leaf leaf_relativeHlawka320Band1BoxCap560660_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560660_3)
      (.split 0 true
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560660_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560660_5))
          (.leaf leaf_relativeHlawka320Band1BoxCap560660_6))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560660_7)
            (.leaf leaf_relativeHlawka320Band1BoxCap560660_8))
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560660_9)
            (.leaf leaf_relativeHlawka320Band1BoxCap560660_10)))))

private def supportIndex_relativeHlawka320Band1BoxCap560660 {n : ℕ} (start : ℕ) (h : start+n≤78)
    (j : Fin n) : Fin 78 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560660_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560660.support (supportIndex_relativeHlawka320Band1BoxCap560660 0 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560660_through78 : ∀ j : Fin 14, ((model_relativeHlawka320Band1BoxCap560660.support (supportIndex_relativeHlawka320Band1BoxCap560660 64 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560660 : ∀ j, ((model_relativeHlawka320Band1BoxCap560660.support j).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560660 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560660_through64 a
    rwa [hEq] at hValid
  by_cases ht78 : j.val<78
  · let a : Fin 14 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560660 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560660_through78 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560660_0_valid : leaf_relativeHlawka320Band1BoxCap560660_0.Valid model_relativeHlawka320Band1BoxCap560660 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560660_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560660_1_valid : leaf_relativeHlawka320Band1BoxCap560660_1.Valid model_relativeHlawka320Band1BoxCap560660 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560660_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560660_2_valid : leaf_relativeHlawka320Band1BoxCap560660_2.Valid model_relativeHlawka320Band1BoxCap560660 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560660_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560660_3_valid : leaf_relativeHlawka320Band1BoxCap560660_3.Valid model_relativeHlawka320Band1BoxCap560660 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560660_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560660_4_valid : leaf_relativeHlawka320Band1BoxCap560660_4.Valid model_relativeHlawka320Band1BoxCap560660 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560660_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560660_5_valid : leaf_relativeHlawka320Band1BoxCap560660_5.Valid model_relativeHlawka320Band1BoxCap560660 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560660_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560660_6_valid : leaf_relativeHlawka320Band1BoxCap560660_6.Valid model_relativeHlawka320Band1BoxCap560660 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560660_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560660_7_valid : leaf_relativeHlawka320Band1BoxCap560660_7.Valid model_relativeHlawka320Band1BoxCap560660 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560660_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560660_8_valid : leaf_relativeHlawka320Band1BoxCap560660_8.Valid model_relativeHlawka320Band1BoxCap560660 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560660_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560660_9_valid : leaf_relativeHlawka320Band1BoxCap560660_9.Valid model_relativeHlawka320Band1BoxCap560660 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560660_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560660_10_valid : leaf_relativeHlawka320Band1BoxCap560660_10.Valid model_relativeHlawka320Band1BoxCap560660 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560660_10 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560660 : tree_relativeHlawka320Band1BoxCap560660.Valid model_relativeHlawka320Band1BoxCap560660 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band1BoxCap560660_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560660_1_valid,leaf_relativeHlawka320Band1BoxCap560660_2_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560660_3_valid,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560660_4_valid,leaf_relativeHlawka320Band1BoxCap560660_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560660_6_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560660_7_valid,leaf_relativeHlawka320Band1BoxCap560660_8_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560660_9_valid,leaf_relativeHlawka320Band1BoxCap560660_10_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560660 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560660.orders model_relativeHlawka320Band1BoxCap560660.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560660,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560660.orders model_relativeHlawka320Band1BoxCap560660.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560660.orders model_relativeHlawka320Band1BoxCap560660.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560660.caps j).Valid (263/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560660_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_6_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560660.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560660.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560660,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560660.signs i (model_relativeHlawka320Band1BoxCap560660.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560660 p (263/80 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridRelative33d10n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative33d10n128,support_relativeHlawka320Band1BoxCap560660,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560660 valid_relativeHlawka320Band1BoxCap560660
private def cap_relativeHlawka320Band1BoxCap560661_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(261309/100000000:ℚ),(261309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560661_1_valid : cap_relativeHlawka320Band1BoxCap560661_1.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560661_1) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560661_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493685805791/2500000000000:ℚ),(130557/50000000:ℚ),(2281851/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560661_2_valid : cap_relativeHlawka320Band1BoxCap560661_2.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560661_2) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(5244423839/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560661 : ChartReplay 128 52 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative33d10n128 (by decide) (33/23:ℚ) 88907932999787939135820116504973432405627690371011372748422758189430304639514878942125833722394849945369305566242967060107737723144083651105203718325270792517370890417137077768470792515316999779426587056117460043183595284270134429637658186658503665466309152223520686579194948685046957124494879642330921175313475788242611887047512821909356910794422674031365682009250376126821227373366630139084788022179273932563490523888096227284717663400105837880825780616822359497782446646359083181475385435942339300508323928798962875461671393266952878819954099722934802259322708817693688830155325268243727863665596535278093900384302802138526319697025761616818571831548071467499381228076886964426495774927390328586060102082417147686134689475792369147244998451597208767418683023460395653163407116794068388504142339547502039751143606483435625146359465863444269274554503184652195181581632718328362574491162383418750142688386469227643579395127300704113378206298653149416958186878608827756027234473342940405003488109830975614953432248917221783446278104915972283384398471535308826263194666164092121971807144674267018899770396050789270771918777692884330853354611650484615335987504654420012652719427094845883842122762574857341007914121341443213072507146046485406885561000859594234187149556159153861652025908062124984713360895275951847274910093020925931044704085713795208 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560660_1,cap_relativeHlawka320Band1BoxCap560661_1,cap_relativeHlawka320Band1BoxCap560661_2,cap_relativeHlawka320Band1BoxCap560660_2,cap_relativeHlawka320Band1BoxCap560660_0,cap_relativeHlawka320Band1BoxCap560660_4,cap_relativeHlawka320Band1BoxCap560660_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560661_0 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3616159845954415267928066771234392671260558161731611737431097128298308307577101705834053994542702166742552451765917417294205000577292030467522737968178579701527000260135566888165487357817704491192480985998036396407104241703958926138005682072400128 (-7120023571235687858160189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560661_1 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3613499464477285119915804207909066525588796723705673973184251306232436531264598330350631736518887667804171483663144180184856647471739022153981350764313943091155848653552887437973401607366961493173598025396886344640793241768928415726877880919077120 (-3557392677661760234276191/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560661_2 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3613192475344058186048094063428503323442423103380911175308244814806518733004027784119209436759667072182353867591318963480369660928584063776425908933519259623067078926553169429019086282522248750063565077662744026123987453947883911728508723878834304 (-7114181004615058071440751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560661_3 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3616527915141724604090571707541396117345164471311860670832066621545358144129779601845978135198200779814715059714994752124758280847974877650811652111545048484154764561335322492844450010104570670981285289309414497932537116452124289603938408837755140 (-3560374128599688556290281/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560661_4 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3615713193175138250660935142787685493318154785208503854747509127764796298217626993603935531259603391580318813991107777115065532582858124646337865650249528426799801938989926397796595849323471200317358313092706751028637633404783189944188114437222656 (-3559572086917134471119187/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560661_5 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3616875693769488976149774906767200342595046773032155325267175045693790400353579041146059463985554528267099667923790323910374296870574075299896797508350964531281294716364926240673897474278262083242128840197274279178937164723631890784778879525531904 (-3560716523485103558027781/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560661_6 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3615135550377958717071268648251510110041540150878293715441369802209644424863465106305027124525465676038290866695706493252882398606820530959181766011687419938205807513784125348417017625878079300621489474691514642226189783416482199194019249733775488 (-3559003408912793369415281/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560661_7 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3613760845433667510515959918335375600775533013115769655520375998728753674688040090484005876784549353867680346275951746009325307550778270997365375705294621600642285416535403835038489162359872313296261043994960843963189335437490541587784031409352960 (-3557649977591841577799279/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560661_8 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3615734942362839245498118203507498204489543306099183739499545807039927225585480468954693424617947312155263380506609286408401936560571395959831683996400117201769977437157687196394544070706148910533544454538675851808768042245883197861042167451037952 (-7119186900749468828090751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560661_9 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3613688773574543276816955089767188285059683523285349672281259506879622309180377847407359808312932366053130307182921768364011100538383926165350770324461774704739580099931102627142731947243727126668905379420657110919349938661177474018612770214482048 (-3557579120889518828370843/854750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560661 : ChartTree 52 7 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560661_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560661_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560661_2))
      (.leaf leaf_relativeHlawka320Band1BoxCap560661_3))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560661_4)
          (.leaf leaf_relativeHlawka320Band1BoxCap560661_5))
        (.leaf leaf_relativeHlawka320Band1BoxCap560661_6))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560661_7)
          (.leaf leaf_relativeHlawka320Band1BoxCap560661_8))
        (.leaf leaf_relativeHlawka320Band1BoxCap560661_9)))

private theorem support_relativeHlawka320Band1BoxCap560661 : ∀ j, ((model_relativeHlawka320Band1BoxCap560661.support j).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560661_0_valid : leaf_relativeHlawka320Band1BoxCap560661_0.Valid model_relativeHlawka320Band1BoxCap560661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560661_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560661_1_valid : leaf_relativeHlawka320Band1BoxCap560661_1.Valid model_relativeHlawka320Band1BoxCap560661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560661_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560661_2_valid : leaf_relativeHlawka320Band1BoxCap560661_2.Valid model_relativeHlawka320Band1BoxCap560661 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560661) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560661_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560661_3_valid : leaf_relativeHlawka320Band1BoxCap560661_3.Valid model_relativeHlawka320Band1BoxCap560661 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560661) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560661_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560661_4_valid : leaf_relativeHlawka320Band1BoxCap560661_4.Valid model_relativeHlawka320Band1BoxCap560661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560661_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560661_5_valid : leaf_relativeHlawka320Band1BoxCap560661_5.Valid model_relativeHlawka320Band1BoxCap560661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560661_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560661_6_valid : leaf_relativeHlawka320Band1BoxCap560661_6.Valid model_relativeHlawka320Band1BoxCap560661 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560661) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560661_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560661_7_valid : leaf_relativeHlawka320Band1BoxCap560661_7.Valid model_relativeHlawka320Band1BoxCap560661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560661_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560661_8_valid : leaf_relativeHlawka320Band1BoxCap560661_8.Valid model_relativeHlawka320Band1BoxCap560661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560661_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560661_9_valid : leaf_relativeHlawka320Band1BoxCap560661_9.Valid model_relativeHlawka320Band1BoxCap560661 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560661) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560661_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560661 : tree_relativeHlawka320Band1BoxCap560661.Valid model_relativeHlawka320Band1BoxCap560661 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560661_0_valid,leaf_relativeHlawka320Band1BoxCap560661_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560661_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560661_3_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560661_4_valid,leaf_relativeHlawka320Band1BoxCap560661_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560661_6_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560661_7_valid,leaf_relativeHlawka320Band1BoxCap560661_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560661_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560661 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560661.orders model_relativeHlawka320Band1BoxCap560661.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560661,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560661.orders model_relativeHlawka320Band1BoxCap560661.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560661.orders model_relativeHlawka320Band1BoxCap560661.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560661.caps j).Valid (263/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560660_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560661_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560661_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560661.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560661.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560661,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560661.signs i (model_relativeHlawka320Band1BoxCap560661.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560661 p (263/80 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridRelative33d10n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative33d10n128,support_relativeHlawka320Band1BoxCap560661,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560661 valid_relativeHlawka320Band1BoxCap560661
private def cap_relativeHlawka320Band1BoxCap560662_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(156016421791/156250000000:ℚ),(1457229/100000000:ℚ),(26751/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560662_7_valid : cap_relativeHlawka320Band1BoxCap560662_7.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560662_7) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1100159257/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(1100159257/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560662_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1996491450463/2000000000000:ℚ),(1457117/100000000:ℚ),(18749/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560662_8_valid : cap_relativeHlawka320Band1BoxCap560662_8.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560662_8) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1100159257/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(1100159257/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560662_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9954127648653/10000000000000:ℚ),(1553237/50000000:ℚ),(260571/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560662_9_valid : cap_relativeHlawka320Band1BoxCap560662_9.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560662_9) (p:=(263/80:ℚ)) (caps:=![⟨(5092155941/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5244423839/500000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560662_11 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(156016421791/156250000000:ℚ),(1457229/100000000:ℚ),(130557/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560662_11_valid : cap_relativeHlawka320Band1BoxCap560662_11.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560662_11) (p:=(263/80:ℚ)) (caps:=![⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5092155941/1250000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560662_12 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26771/50000000:ℚ),(261309/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560662_12_valid : cap_relativeHlawka320Band1BoxCap560662_12.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560662_12) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(1100159257/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1100159257/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560662_13 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1249675364953/1250000000000:ℚ),(18763/4000000:ℚ),(261289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560662_13_valid : cap_relativeHlawka320Band1BoxCap560662_13.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560662_13) (p:=(263/80:ℚ)) (caps:=![⟨(1100159257/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1100159257/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10742161263/10000000000000:ℚ),(10742161263/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560662 : ChartReplay 128 165 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative33d10n128 (by decide) (33/23:ℚ) 219501618275576934891677629004706949778351207602483250328098474823325254525297512853157151981573746738703305260927193040153289363743807168495192781069552333141856018372566703223172311674994645685846667126877317121032836914173169243596381770612119391280083103741009740767863631646094409390942966113350852644162467422323297683767110195302081548978643387598055887983469384299760177415130478073298222850327116875283130957271710470551283129322794624779741549737064425660392943427232641130444398105974053942468394425853489605382188540538789667186813290263980632170092598436051859038622899873194542772371599264968782454636058223525566082472470058495809136515952468198955075769280780707151248421602333897441131306463333047786316195791633762065973033396833458505282266215373105833204596579249170634555305189886947686311317186850368284413203091716357077523688716584028530862983899768440052806718762285281157870351521720927028335386600218545665834771619022665005695748233653440041660474531908224294762915086808984028718062728985930643358781740304936215585277455575099371037921619668402672903558058649010331166197741926631175500629395851239925801534041781971780548214081362008882463620157897367129494189569706903965945647690297860224810311283851278283085895908011418664567338975086916812248388234089845908088315304812415400635293859210877195460755970135775357186017370832599585826382734136438410452115450131315853404804144053364128436658591138397219526316662580224186876153000612768618105301309173555366034787796132705894991845650457536647414440374629012584826698248811295340256815341766856258010812930414784475175729564211121032276186170184136383657365640546330452144800750077406624576759925839844630094901294946457850440297248732356884328717656781840985967916219419385442657611157466557997938984469478780486240754046086979631548222949088743847395380811224519022411342467129355404695764632197431217867008635757172958564143911543272698339875423800143223049709532144189507200960486198478791111314726688019112807241947588923248153009735670488156616978410791229723413378637160129317962225361121273631581098786031837034874070048743357521772856490614698847124963422246618770819549393538110250282984043414645500292504004964659981078201294621005592725657927086977346110489465029413913878573055170858948447762788181211034047174959884480225655082517683666448587477476660843181803374919923928206164549282277135935282726643840865768733798173074862424914135044982301635603797975745466638921079957140019434602770827250296982445497108490169005588342094844622740246399257585438346920976930097318704252266767480665339466813468449401742222828383008962636851945561962890201774493061689865305343134362614881130498562190375314147502453980673618714440433989127939667466018531875096285712057001972333279391158229660835668706008344032890209666129218438050188816756844129938153891295081410844652844296239515217244678765112608828398540885772369943610759023445087344705475991765519693415265168998857325927231399526626040333587423355657532896203260339120006518246169375039224724138672505402734770965995701996921481192898582623852653425085632840532840612215428534940562648910625167476923109382165121790156229067372742939337065428972500233490316988340632666444799836387484340091514863296130251731518082314828914332152304655129758180586048005947062044730615027625669585624302287302607491219846402501539527046711440723845191653371203515454004058152068923453633875460776175886305535410856023549203259482668729090640585062830820518970068394271059405056749800750283068424486079771207229200132106007144413066089908028495522270081657795197891078871238629113759735983565853925196988032472678068535668627575992639346355908240439750167905820096517598932524477430634169350834448818005300517668631170924746918771158161167065904701282394555657661644895987188912990966596358241649235011983969942579930337584547899616985207423991852621355130084139720617732059503945400888491080900967309689821542705470997700312275085099811508197821783581625905438267129997118973528087220102308601171460937995869670454426559430078446049535947270256822259317294544223852703353101968068808756554523235380824757817366034687917306597167094231019039056719367631549931253090790657561293211660756560843877126588299069896822246667603328207994496650394424 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560660_1,cap_relativeHlawka320Band1BoxCap560661_1,cap_relativeHlawka320Band1BoxCap560660_4,cap_relativeHlawka320Band1BoxCap560660_3,cap_relativeHlawka320Band1BoxCap560660_2,cap_relativeHlawka320Band1BoxCap560660_6,cap_relativeHlawka320Band1BoxCap560660_0,cap_relativeHlawka320Band1BoxCap560662_7,cap_relativeHlawka320Band1BoxCap560662_8,cap_relativeHlawka320Band1BoxCap560662_9,cap_relativeHlawka320Band1BoxCap560661_2,cap_relativeHlawka320Band1BoxCap560662_11,cap_relativeHlawka320Band1BoxCap560662_12,cap_relativeHlawka320Band1BoxCap560662_13,cap_relativeHlawka320Band1BoxCap560660_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560662_0 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616110591207178759391150536643481055993726608302160296737840791199911015496919492723411867759925294436815811152765438563450123308387340314535568201466488754761070934757062356304611944458933081369893036931876381725632697386583185546488099373146241 (-7119926640839568329280567/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_1 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616038258878741038827019428104732877581536566784008085777826113808966570348384082365933995884666340188220714650733434719769647279657989397522777697630965097803712091651297610571636395278605005025684402002357695321503448670044875193880991912288385 (-3559892071333472295060189/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_2 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3599829383716596925984320102331788636318060478304442935511122324979257709945385326274957598750820888242985124719520531912895468625005396041983155148792962833526851204018710779405403875430687188297535861878838093157290196464146432960841674692038785 (-7087869763843195099190751/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_3 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616169691694476893122976979477612452301385558337163634430132461745602547107664296703817953120706888948698018650986053927866246379473697834815883673907507532666074448504298953103357448515811654009232107560679841516167946483872830282857218079346817 (-356002151512435932145047/85475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_4 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616768250177553091177700074471704161936531330446485140190511761408062621957373622050769206704006100608780649343061247122430849912798922874655074373591484231989308097432504007356588238969937336654204801121675391135107150934881481154819723365634179 (-3560610729780292540622157/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_5 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616917525141283129349431453479440015324347044766669183557194247612316275817758633183792396271500854760016602894809066631917226218270514306565396583722959836601939571804907055397571347286295656072286603991705762405360706115815000861120391496675592 (-7121515327042506198210189/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_6 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616347800611242208296500832330084711626115931733753181293384948132494926576619804116987009816357277405443284756663118590859909085815675907334444658815951484268846351388978704587064344124692180615803256774993909432976999512057900799492457676161152 (-3560196750712568589967803/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_7 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3609490633362692400890134370517633618349910915381955404848517431279538325684867849643779477323953150962613184220618691299333807515901092845213410305125188051378713215340063099513761920637473710829560995743979929744637573859996142621131457907732738 (-7106892154490513736446181/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_8 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3617014888570775588539789527966666836171625240873569416527279725154923031826471378002327494083400176969696902685778725614631383629487508189310628840793343759531821941733141858635384076088943139473426504911914308759390843176933571945212165106057347 (-7121706997189288915958061/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_9 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616758039780453094424917761659868745219570130042887643586508108681559810172709618532873963870028229937319788856708983651976239028719602455208641954035851760430931528293962041711899162530351055619280186892101207659328897539256637631403901849776392 (-356060071951807314203583/85475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_10 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616860404220769671401106133204591247341789608204537685127774468383465967265285606384184626589579631552594505850039366083143245776464887851874328751891278284878061719408301110025404146028532869299256678908738247100592423328512281880859843313611016 (-1780350718805396480411931/427375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_11 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616720454058474009925488081332538966436706590074305856909089980185603316374460605476443404438155994190752302962186724900289186218159293497855342680930900711199122413027634245859072667609942023800411495568625029308429139839122425954467502868214024 (-7121127243134416734010407/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_12 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616857382776730452900887857038365726009466146478094738880312447752983364958352290518698233367784003950042512297931109283395055103683917623175737796813860077619876371081858719320016796217001380551823136607370427359767281624229342614398100880568584 (-3560698432882981675362003/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_13 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616310605593234070294595879957379025537894654893417836832692433802935785753626172545643334914474571611731777392243504402651250583383542452964714380899316898759519441657027723200935844561389754319576393906216386418387039282259069500183473601720587 (-3560160155923059387170229/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_14 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616759810971786456210590291647244968616141202243364434337455302042841071364498323338480751214467206081730751119110847321757115933229982858482309749584576538365336227989723939528374209527173261596228611878168415725694481428585626564164383508414592 (-111268825963592409690999/26710937500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_15 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3615665735666166680017272774989378485603299273940899383611968353954306149191295812864028046332071706728655019704937424249306787292754280297977621409622907273618686403001325872853729687741485881468776808125453440839845307666839793175405954922971264 (-7119050684464641670711023/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_16 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3611587671807970363445585520419475034697640470941635834119850705854465634128660440738674992318582310366049762407236512838057089140256658699360687867627334664644299099069631203018591734881321432997135087528566052933470260117893002708397299935031554 (-888877649056537740685749/213687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_17 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616424639058808583739676171954502599059427893732852729721834975171338890349279515403736708829006051863995349992320828518640823460256595824604586917879091528057568761394252466743475971242701559375555340071378830185195464211631576307674464595431554 (-7120544876797894834404627/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_18 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616948677271211808282073489698301021690280577184346990488529085512823434492682411477507648454853675150873649676046340136047746419008833007169151472294150773710416577248334913087032658831016231020632064557732790207060725335293191023872267237970050 (-1424315318896944323435637/341900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_19 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616757623029550298282528293569403047394794770246824714449773491797573786860507282734133301423454043353867236845461205274909655336906366407462543640289123917214407869690055370043608241765576520835052545313937833479113947110411378938685420619247876 (-7121200577117788978121313/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_20 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3615995177254241324543228359626214553341391398639818626791389408472705695129329681356477109229480825289261615664834390436828282651484549791699613839648148443523083942080857008311553479892238500005872982311493260444368632347870703427449836972093698 (-7119699283624061881946181/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_21 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616599387921426784903124479154506867405333707621014588967602028493615438831468177336852974012032176830555035137654533751616562646942270657448271586098621943816456650112303468892403485764677239863266451500490313599392832069414211489717782518509826 (-3560444490764362007386779/854750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_22 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616944666043779337123068507116099412965774469710078999164579110740884995513294650868275866644446434972463688094284386053178280139335462413328595542550508010580045996410147231475085707554410929751793218872268256983249384747671113872873778058604674 (-7121568770908591345196313/1709500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560662_23 : ReplayLeaf 165 15 := (decodeReplayLeaf 16 3616383224437917015086238438603084379237317040893940212602765164037582653858245542568726938982748854743655671178829775702941441380469192798706905544569307742205829042315049578589006662736565595308092817829889723004380364615499822219788933358760196 (-3560231673514628455165281/854750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560662 : ChartTree 165 15 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560662_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560662_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560662_2))
      (.leaf leaf_relativeHlawka320Band1BoxCap560662_3))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.split 0 true
                  (.leaf leaf_relativeHlawka320Band1BoxCap560662_4)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560662_5))
                (.leaf leaf_relativeHlawka320Band1BoxCap560662_6))
              (.leaf leaf_relativeHlawka320Band1BoxCap560662_7))
            (.split 2 true
              (.split 0 false
                (.split 1 false
                  (.split 0 true
                    (.leaf leaf_relativeHlawka320Band1BoxCap560662_8)
                    (.split 2 false
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band1BoxCap560662_9)
                        (.leaf leaf_relativeHlawka320Band1BoxCap560662_10))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band1BoxCap560662_11)
                        (.leaf leaf_relativeHlawka320Band1BoxCap560662_12))))
                  (.leaf leaf_relativeHlawka320Band1BoxCap560662_13))
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560662_14)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560662_15)))
              (.leaf leaf_relativeHlawka320Band1BoxCap560662_16)))
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560662_17)
            (.leaf leaf_relativeHlawka320Band1BoxCap560662_18)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560662_19))
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560662_20)
            (.leaf leaf_relativeHlawka320Band1BoxCap560662_21))
          (.leaf leaf_relativeHlawka320Band1BoxCap560662_22))
        (.leaf leaf_relativeHlawka320Band1BoxCap560662_23)))

private def supportIndex_relativeHlawka320Band1BoxCap560662 {n : ℕ} (start : ℕ) (h : start+n≤165)
    (j : Fin n) : Fin 165 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560662_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560662.support (supportIndex_relativeHlawka320Band1BoxCap560662 0 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560662_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560662.support (supportIndex_relativeHlawka320Band1BoxCap560662 64 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560662_through165 : ∀ j : Fin 37, ((model_relativeHlawka320Band1BoxCap560662.support (supportIndex_relativeHlawka320Band1BoxCap560662 128 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560662 : ∀ j, ((model_relativeHlawka320Band1BoxCap560662.support j).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560662 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560662_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560662 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560662_through128 a
    rwa [hEq] at hValid
  by_cases ht165 : j.val<165
  · let a : Fin 37 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560662 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560662_through165 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560662_0_valid : leaf_relativeHlawka320Band1BoxCap560662_0.Valid model_relativeHlawka320Band1BoxCap560662 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560662_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_1_valid : leaf_relativeHlawka320Band1BoxCap560662_1.Valid model_relativeHlawka320Band1BoxCap560662 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560662_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_2_valid : leaf_relativeHlawka320Band1BoxCap560662_2.Valid model_relativeHlawka320Band1BoxCap560662 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560662_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_3_valid : leaf_relativeHlawka320Band1BoxCap560662_3.Valid model_relativeHlawka320Band1BoxCap560662 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560662_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_4_valid : leaf_relativeHlawka320Band1BoxCap560662_4.Valid model_relativeHlawka320Band1BoxCap560662 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560662_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_5_valid : leaf_relativeHlawka320Band1BoxCap560662_5.Valid model_relativeHlawka320Band1BoxCap560662 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560662_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_6_valid : leaf_relativeHlawka320Band1BoxCap560662_6.Valid model_relativeHlawka320Band1BoxCap560662 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560662_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_7_valid : leaf_relativeHlawka320Band1BoxCap560662_7.Valid model_relativeHlawka320Band1BoxCap560662 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560662_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_8_valid : leaf_relativeHlawka320Band1BoxCap560662_8.Valid model_relativeHlawka320Band1BoxCap560662 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560662_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_9_valid : leaf_relativeHlawka320Band1BoxCap560662_9.Valid model_relativeHlawka320Band1BoxCap560662 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560662_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_10_valid : leaf_relativeHlawka320Band1BoxCap560662_10.Valid model_relativeHlawka320Band1BoxCap560662 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560662_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_11_valid : leaf_relativeHlawka320Band1BoxCap560662_11.Valid model_relativeHlawka320Band1BoxCap560662 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560662_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_12_valid : leaf_relativeHlawka320Band1BoxCap560662_12.Valid model_relativeHlawka320Band1BoxCap560662 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560662_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_13_valid : leaf_relativeHlawka320Band1BoxCap560662_13.Valid model_relativeHlawka320Band1BoxCap560662 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560662_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_14_valid : leaf_relativeHlawka320Band1BoxCap560662_14.Valid model_relativeHlawka320Band1BoxCap560662 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560662_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_15_valid : leaf_relativeHlawka320Band1BoxCap560662_15.Valid model_relativeHlawka320Band1BoxCap560662 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560662_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_16_valid : leaf_relativeHlawka320Band1BoxCap560662_16.Valid model_relativeHlawka320Band1BoxCap560662 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560662_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_17_valid : leaf_relativeHlawka320Band1BoxCap560662_17.Valid model_relativeHlawka320Band1BoxCap560662 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560662_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_18_valid : leaf_relativeHlawka320Band1BoxCap560662_18.Valid model_relativeHlawka320Band1BoxCap560662 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560662_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_19_valid : leaf_relativeHlawka320Band1BoxCap560662_19.Valid model_relativeHlawka320Band1BoxCap560662 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560662_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_20_valid : leaf_relativeHlawka320Band1BoxCap560662_20.Valid model_relativeHlawka320Band1BoxCap560662 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560662_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_21_valid : leaf_relativeHlawka320Band1BoxCap560662_21.Valid model_relativeHlawka320Band1BoxCap560662 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560662_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_22_valid : leaf_relativeHlawka320Band1BoxCap560662_22.Valid model_relativeHlawka320Band1BoxCap560662 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560662_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560662_23_valid : leaf_relativeHlawka320Band1BoxCap560662_23.Valid model_relativeHlawka320Band1BoxCap560662 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560662) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560662_23 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560662 : tree_relativeHlawka320Band1BoxCap560662.Valid model_relativeHlawka320Band1BoxCap560662 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560662_0_valid,leaf_relativeHlawka320Band1BoxCap560662_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560662_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560662_3_valid⟩,⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560662_4_valid,leaf_relativeHlawka320Band1BoxCap560662_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560662_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560662_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560662_8_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560662_9_valid,leaf_relativeHlawka320Band1BoxCap560662_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560662_11_valid,leaf_relativeHlawka320Band1BoxCap560662_12_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560662_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560662_14_valid,leaf_relativeHlawka320Band1BoxCap560662_15_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560662_16_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560662_17_valid,leaf_relativeHlawka320Band1BoxCap560662_18_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560662_19_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560662_20_valid,leaf_relativeHlawka320Band1BoxCap560662_21_valid⟩,leaf_relativeHlawka320Band1BoxCap560662_22_valid⟩,leaf_relativeHlawka320Band1BoxCap560662_23_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560662 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560662.orders model_relativeHlawka320Band1BoxCap560662.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560662,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560662.orders model_relativeHlawka320Band1BoxCap560662.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560662.orders model_relativeHlawka320Band1BoxCap560662.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560662.caps j).Valid (263/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560660_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560661_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560662_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560662_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560662_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560661_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560662_11_valid
    · exact cap_relativeHlawka320Band1BoxCap560662_12_valid
    · exact cap_relativeHlawka320Band1BoxCap560662_13_valid
    · exact cap_relativeHlawka320Band1BoxCap560660_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560662.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560662.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560662,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560662.signs i (model_relativeHlawka320Band1BoxCap560662.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560662 p (263/80 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridRelative33d10n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative33d10n128,support_relativeHlawka320Band1BoxCap560662,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560662 valid_relativeHlawka320Band1BoxCap560662
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (263/80 : ℝ)≤p) (hb : p≤(33/10 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560660 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560661 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560662 p ha hb X h he ht

#print axioms solution
