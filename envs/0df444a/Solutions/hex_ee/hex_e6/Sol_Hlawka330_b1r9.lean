-- Prove2me | solution 1 for Hlawka330.b1r9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:29:05.856485+00:00
-- url     : https://prove2.me/submissions/2f653fdd-5b1c-4139-b93b-ca3b0ff15f8f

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

def gridExponentsRelative269d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223120779269, 10223120779272), (10447699309133, 10447699309136), (10673722809586, 10673722809589),
  (10901178802370, 10901178802373), (11130055099492, 11130055099495), (11360339792359, 11360339792362), (11592021241454, 11592021241457),
  (11825088066545, 11825088066548), (12059529137372, 12059529137375), (12295333564800, 12295333564803), (12532490692399, 12532490692402),
  (12770990088421, 12770990088424), (13010821538163, 13010821538166), (13251975036683, 13251975036686), (13494440781851, 13494440781854),
  (13738209167712, 13738209167715), (13983270778156, 13983270778159), (14229616380856, 14229616380859), (14477236921483, 14477236921486),
  (14726123518159, 14726123518162), (14976267456160, 14976267456163), (15227660182832, 15227660182835), (15480293302719, 15480293302722),
  (15734158572905, 15734158572908), (15989247898527, 15989247898530), (16245553328483, 16245553328486), (16503067051304, 16503067051307),
  (16761781391191, 16761781391194), (17021688804207, 17021688804210), (17282781874615, 17282781874618), (17545053311353, 17545053311356),
  (17808495944647, 17808495944650), (18073102722749, 18073102722752), (18338866708791, 18338866708794), (18605781077761, 18605781077764),
  (18873839113583, 18873839113586), (19143034206307, 19143034206310), (19413359849390, 19413359849393), (19684809637086, 19684809637089),
  (19957377261910, 19957377261913), (20231056512206, 20231056512209), (20505841269788, 20505841269791), (20781725507660, 20781725507663),
  (21058703287819, 21058703287822), (21336768759128, 21336768759131), (21615916155255, 21615916155258), (21896139792686, 21896139792689),
  (22177434068797, 22177434068800), (22459793459988, 22459793459991), (22743212519881, 22743212519884), (23027685877567, 23027685877570),
  (23313208235918, 23313208235921), (23599774369937, 23599774369940), (23887379125174, 23887379125177), (24176017416175, 24176017416178),
  (24465684224995, 24465684224998), (24756374599736, 24756374599739), (25048083653144, 25048083653147), (25340806561240, 25340806561243),
  (25634538561990, 25634538561993), (25929274954019, 25929274954022), (26225011095355, 26225011095358), (26521742402215, 26521742402218),
  (26819464347819, 26819464347822)
]

def supportGridRelative269d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative269d80n64[i.val]!⟩

theorem supportGridValidRelative269d80n64 : supportGridRelative269d80n64.Valid (269/189:ℚ) (269/189:ℚ) := by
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
private def cap_relativeHlawka330Band1Box0090_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0090_0_valid : cap_relativeHlawka330Band1Box0090_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0090_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0090_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(112521/50000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0090_1_valid : cap_relativeHlawka330Band1Box0090_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0090_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0090_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0090_2_valid : cap_relativeHlawka330Band1Box0090_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0090_2) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0090_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0090_3_valid : cap_relativeHlawka330Band1Box0090_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0090_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0090_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0090_4_valid : cap_relativeHlawka330Band1Box0090_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0090_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0090_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0090_5_valid : cap_relativeHlawka330Band1Box0090_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0090_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0090_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0090_6_valid : cap_relativeHlawka330Band1Box0090_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0090_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0090_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954061506579/10000000000000:ℚ),(32229/1562500:ℚ),(32229/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0090_7_valid : cap_relativeHlawka330Band1Box0090_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0090_7) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0090_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0090_8_valid : cap_relativeHlawka330Band1Box0090_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0090_8) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0090 : ChartReplay 64 86 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n64 (by decide) (269/189:ℚ) 658747285843057376890918341269789296850571116014948471656664294968941775039187475131920832281635929052543516334773512004140631217530537430794580391791160043402065442514400944724238384072798388266007191901030347517344132137715995786320195858097055286812428803447089255497787176703010548704422328114649579885121766245600491859761185190164967935378248632125177069466551746735450601288205278067311691694561888493180453713086251474897817331912419957485484996120078544926562371127397074987701108135136002954402786785205681743752684660363391480555565240496283124520890371359558007528069301388260196160430831182064840591635887832588401021593232971067623262803323596087494400843420552435717070737498851154305751684009476636954351464322906425222953899113854423495722427666681284754032037188244599233103713769801356987087277871483769423302684234357646102081178541435713312810268783256828152453810282323417416314874475161441127750338440403641069248350495872930224448462464384654442384013020073899151560631646601642801306238969069779481673809354194739253565518092791497507052377366881063982922530008282978451013818534727493055388250881211474806119196989718199288337689842901779496737929259942917414968580851945441762009735522721823371784139098434431635731058277607847378270055783987984688586999065224778653709336705405479692707935874955525626154230038180033296519023769422174377914768621494386493700548618838311033817210808956975526594336818851908596586674225866736699180284646415096147871868946161671754046897996443411470109749047490881310603080573596562770372222239947694751882821235620379008483771070254165571201412571852491616121080408578235956653580632036162981396942650717461296426310417923417238731015165324354757453011802036864800772028844537553555905800515820119114717541494162608710732891865295550227014648432282124984499292491529214795592626661117458267481669099399307194342094319866135623339875018618807334758571217706317971983104749223185028954392517101457558304538143830253016202950848483195608482839192369145195411088695588092252841632319623214775016034732705104159152827204085067307476524225504236113314993882580896324024945287041263936012229615052662246658267201277473359211781300204454325913539623433723551593440610801923 j.val
  caps := ![cap_relativeHlawka330Band1Box0090_0,cap_relativeHlawka330Band1Box0090_1,cap_relativeHlawka330Band1Box0090_2,cap_relativeHlawka330Band1Box0090_3,cap_relativeHlawka330Band1Box0090_4,cap_relativeHlawka330Band1Box0090_5,cap_relativeHlawka330Band1Box0090_6,cap_relativeHlawka330Band1Box0090_7,cap_relativeHlawka330Band1Box0090_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0090_0 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3735936217100324482340817258763616622299078494260456912314313833028350666899947981946793384825085632925125540708367072678746270937774510164920782686895453651349591019790619378391290165685858585213544033592921560182854340995398550699208374902849792 (-1075732170860504127/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_1 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3735935826396353785527441554906172284793255242610361857314654051918781254269734392531910251810589565642726114402241589868515875606215352668018064305613678788504904621825280129899262324105680570520926752513415179650898078561298295223485651384533248 (-537866029461585133/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_2 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3737189725672911742426324018452397038838889058797084146447737128411339498966978448134342065752087284218583692555150087512350256381539614284772423823642994040631196239209748916887738394885666613660953230325410606137948846073094415210761419498496128 (-269023276901178171/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_3 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3736402040421096467063838499265536093977814732427161044261886278177054854728507633226057686987763763139185395188733657479429904316384644219365534498830014096491894194978083524030687752700680499758080622231012488780822082096381258797209877431714052 (-1075866330402133469/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_4 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3736665947929822729044674958819375804120992863810738080643951873181588038678086857088573921230348245684994201099155934687772174355250811935809337741614299218575560240720629782574533461888393187453686483084853440144899925843435060241146322077876480 (-1075942284668224949/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_5 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3736104428183166676735596510052495809174598933633186909339090893834016624212838441059900183349515316436211853956756656949376088517774135155994686099790933134241113383070550613782427787714764595506008424200003201047371648750253458844393391018209408 (-268945153342260489/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_6 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3719743048237800761240166192469785953651899230535994530273547189097724123916759566905865041221233303355625132205775862540067055078746905641149167736936973689731689774371881547031996203140911313692156918219699534388784450955437296224010848511459458 (-10710695001100347/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_7 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3735970260439635523048289333608313061629582154342180394288913785921629577671837175522054970206160847918593846397198233116159827799699127430903193311453806741871571864632728664199995699861309246209337583781045438892190919497364711388771470658765056 (-67233873939833399/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_8 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3735348311812181748711453607973887494594299667700650409287150486414954096594774580130079105651344001152551200763369070687881813414362831734736725218357668893229768962637377879952476566025833575099947729664724584708749605476389964257689822472908928 (-1075562911343083719/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_9 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3734698180404975511233989552644348934050182673037133260155847302603638726703167358338859297161787051605166096792600964290174929283444490708935856314293531000724640695354070496775228107004710166040146431231484912572849762581421032873935585394819332 (-43015027737746939/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_10 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3736464344680953208032301615098975720047041864226368808681166057945257490183305511098127574973008362153852150129597856483301865742341441058846388801200568395394273480139251204692824045818391730676702344378842920926228138242812526465441894037455104 (-537942131809923233/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_11 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3736146493977342740994903395455375360527666554662932652299417901802382441702499289558797130980422634402518246472679025934820114996859252914422302189083155087595778054241285433178888306031871244093514881120230266532881608324200243029961611604476032 (-215158547281216171/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_12 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3736277197478999525083845571422990215502546257342469017460955395744857287073180166303781614267272511233904022819618765846742450936867133316377638384809056868167673341513076620916780599232459668833023308725541935544527492680851049539979655409828100 (-134478794970863033/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_13 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3736914018904270955165832892064506618979887851871061503523818826616306056550369788990907076547262431337497457500440284938381275156851736753242732995565757167136700125357395193749458316817757108227541425639747685502565090982747902267024332909183236 (-67250857491265827/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_14 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3736553841937169612653397588834708478460397547660458183584544457502570831932087269663435185789938358504958743887818686806465770890011127117335583536229312782826864876749170282908781824152901495613892090383055453922594176286401784833684470548136192 (-1075910009511139489/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_15 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3736292669356237973384953191341394838410484431060062775946438827858107290360321908208714937798306185160657834838212447465848556247218835337207753505173398780961232601422289784164579318072388261228987414362321218546796618256028692043803113946611970 (-53791741350948399/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0090_16 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3735681347876786272998699795610610530843485140198397070280585621610010358470080012925896915415557414873229692561700136032734084398448807590053193727121114610852685307327363448309081168546719761380785196845227106789895958137810923469468640395436162 (-8605270222370907/2000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0090 : ChartTree 86 9 :=
  .split 2 false
    (.split 0 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band1Box0090_0)
              (.leaf leaf_relativeHlawka330Band1Box0090_1))
            (.leaf leaf_relativeHlawka330Band1Box0090_2))
          (.leaf leaf_relativeHlawka330Band1Box0090_3))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band1Box0090_4)
          (.leaf leaf_relativeHlawka330Band1Box0090_5)))
      (.leaf leaf_relativeHlawka330Band1Box0090_6))
    (.split 0 true
      (.split 1 false
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0090_7)
              (.leaf leaf_relativeHlawka330Band1Box0090_8))
            (.leaf leaf_relativeHlawka330Band1Box0090_9))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0090_10)
              (.leaf leaf_relativeHlawka330Band1Box0090_11))
            (.leaf leaf_relativeHlawka330Band1Box0090_12)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0090_13)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0090_14)
            (.leaf leaf_relativeHlawka330Band1Box0090_15))))
      (.leaf leaf_relativeHlawka330Band1Box0090_16))

private def supportIndex_relativeHlawka330Band1Box0090 {n : ℕ} (start : ℕ) (h : start+n≤86)
    (j : Fin n) : Fin 86 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0090_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0090.support (supportIndex_relativeHlawka330Band1Box0090 0 (by decide) j)).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0090_through86 : ∀ j : Fin 22, ((model_relativeHlawka330Band1Box0090.support (supportIndex_relativeHlawka330Band1Box0090 64 (by decide) j)).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0090 : ∀ j, ((model_relativeHlawka330Band1Box0090.support j).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0090 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0090_through64 a
    rwa [hEq] at hValid
  by_cases ht86 : j.val<86
  · let a : Fin 22 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0090 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0090_through86 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0090_0_valid : leaf_relativeHlawka330Band1Box0090_0.Valid model_relativeHlawka330Band1Box0090 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0090_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_1_valid : leaf_relativeHlawka330Band1Box0090_1.Valid model_relativeHlawka330Band1Box0090 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0090_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_2_valid : leaf_relativeHlawka330Band1Box0090_2.Valid model_relativeHlawka330Band1Box0090 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0090_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_3_valid : leaf_relativeHlawka330Band1Box0090_3.Valid model_relativeHlawka330Band1Box0090 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0090_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_4_valid : leaf_relativeHlawka330Band1Box0090_4.Valid model_relativeHlawka330Band1Box0090 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0090_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_5_valid : leaf_relativeHlawka330Band1Box0090_5.Valid model_relativeHlawka330Band1Box0090 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0090_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_6_valid : leaf_relativeHlawka330Band1Box0090_6.Valid model_relativeHlawka330Band1Box0090 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0090_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_7_valid : leaf_relativeHlawka330Band1Box0090_7.Valid model_relativeHlawka330Band1Box0090 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0090_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_8_valid : leaf_relativeHlawka330Band1Box0090_8.Valid model_relativeHlawka330Band1Box0090 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0090_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_9_valid : leaf_relativeHlawka330Band1Box0090_9.Valid model_relativeHlawka330Band1Box0090 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0090_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_10_valid : leaf_relativeHlawka330Band1Box0090_10.Valid model_relativeHlawka330Band1Box0090 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0090_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_11_valid : leaf_relativeHlawka330Band1Box0090_11.Valid model_relativeHlawka330Band1Box0090 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0090_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_12_valid : leaf_relativeHlawka330Band1Box0090_12.Valid model_relativeHlawka330Band1Box0090 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0090_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_13_valid : leaf_relativeHlawka330Band1Box0090_13.Valid model_relativeHlawka330Band1Box0090 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0090_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_14_valid : leaf_relativeHlawka330Band1Box0090_14.Valid model_relativeHlawka330Band1Box0090 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0090_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_15_valid : leaf_relativeHlawka330Band1Box0090_15.Valid model_relativeHlawka330Band1Box0090 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0090_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0090_16_valid : leaf_relativeHlawka330Band1Box0090_16.Valid model_relativeHlawka330Band1Box0090 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0090) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0090_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0090 : tree_relativeHlawka330Band1Box0090.Valid model_relativeHlawka330Band1Box0090 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0090_0_valid,leaf_relativeHlawka330Band1Box0090_1_valid⟩,leaf_relativeHlawka330Band1Box0090_2_valid⟩,leaf_relativeHlawka330Band1Box0090_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0090_4_valid,leaf_relativeHlawka330Band1Box0090_5_valid⟩⟩,leaf_relativeHlawka330Band1Box0090_6_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0090_7_valid,leaf_relativeHlawka330Band1Box0090_8_valid⟩,leaf_relativeHlawka330Band1Box0090_9_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0090_10_valid,leaf_relativeHlawka330Band1Box0090_11_valid⟩,leaf_relativeHlawka330Band1Box0090_12_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0090_13_valid,⟨leaf_relativeHlawka330Band1Box0090_14_valid,leaf_relativeHlawka330Band1Box0090_15_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0090_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0090 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0090.orders model_relativeHlawka330Band1Box0090.signs := by
    simpa only [model_relativeHlawka330Band1Box0090,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0090.orders model_relativeHlawka330Band1Box0090.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0090.orders model_relativeHlawka330Band1Box0090.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0090.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0090_0_valid
    · exact cap_relativeHlawka330Band1Box0090_1_valid
    · exact cap_relativeHlawka330Band1Box0090_2_valid
    · exact cap_relativeHlawka330Band1Box0090_3_valid
    · exact cap_relativeHlawka330Band1Box0090_4_valid
    · exact cap_relativeHlawka330Band1Box0090_5_valid
    · exact cap_relativeHlawka330Band1Box0090_6_valid
    · exact cap_relativeHlawka330Band1Box0090_7_valid
    · exact cap_relativeHlawka330Band1Box0090_8_valid
  have hExtra : model_relativeHlawka330Band1Box0090.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0090.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0090,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0090.signs i (model_relativeHlawka330Band1Box0090.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0090 p (67/20 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n64,support_relativeHlawka330Band1Box0090,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0090 valid_relativeHlawka330Band1Box0090
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(269/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0090 p ha hb X h he ht

#print axioms solution
