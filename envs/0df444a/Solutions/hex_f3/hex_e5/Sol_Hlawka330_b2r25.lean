-- Prove2me | solution 1 for Hlawka330.b2r25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:43:53.707201+00:00
-- url     : https://prove2.me/submissions/f1a13eca-7f49-4cb3-9e98-a992d466e19c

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

def gridExponentsRelative137d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110518964500, 10110518964503), (10221391790365, 10221391790368), (10332616875490, 10332616875493),
  (10444192637219, 10444192637222), (10556117511963, 10556117511966), (10668389954826, 10668389954829), (10781008439243, 10781008439246),
  (10893971456634, 10893971456637), (11007277516053, 11007277516056), (11120925143861, 11120925143864), (11234912883396, 11234912883399),
  (11349239294661, 11349239294664), (11463902954013, 11463902954016), (11578902453862, 11578902453865), (11694236402379, 11694236402382),
  (11809903423211, 11809903423214), (11925902155201, 11925902155204), (12042231252116, 12042231252119), (12158889382387, 12158889382390),
  (12275875228842, 12275875228845), (12393187488462, 12393187488465), (12510824872130, 12510824872133), (12628786104394, 12628786104397),
  (12747069923228, 12747069923231), (12865675079808, 12865675079811), (12984600338287, 12984600338290), (13103844475575, 13103844475578),
  (13223406281126, 13223406281129), (13343284556732, 13343284556735), (13463478116317, 13463478116320), (13583985785738, 13583985785741),
  (13704806402594, 13704806402597), (13825938816031, 13825938816034), (13947381886559, 13947381886562), (14069134485870, 14069134485873),
  (14191195496659, 14191195496662), (14313563812452, 14313563812455), (14436238337434, 14436238337437), (14559217986286, 14559217986289),
  (14682501684016, 14682501684019), (14806088365808, 14806088365811), (14929976976858, 14929976976861), (15054166472226, 15054166472229),
  (15178655816686, 15178655816689), (15303443984579, 15303443984582), (15428529959670, 15428529959673), (15553912735007, 15553912735010),
  (15679591312785, 15679591312788), (15805564704210, 15805564704213), (15931831929367, 15931831929370), (16058392017092, 16058392017095),
  (16185244004847, 16185244004850), (16312386938589, 16312386938592), (16439819872657, 16439819872660), (16567541869647, 16567541869650),
  (16695552000296, 16695552000299), (16823849343371, 16823849343374), (16952432985550, 16952432985553), (17081302021319, 17081302021322),
  (17210455552858, 17210455552861), (17339892689939, 17339892689942), (17469612549820, 17469612549823), (17599614257141, 17599614257144),
  (17729896943830, 17729896943833), (17860459748998, 17860459749001), (17991301818846, 17991301818849), (18122422306571, 18122422306574),
  (18253820372269, 18253820372272), (18385495182851, 18385495182854), (18517445911944, 18517445911947), (18649671739811, 18649671739814),
  (18782171853262, 18782171853265), (18914945445568, 18914945445571), (19047991716378, 19047991716381), (19181309871640, 19181309871643),
  (19314899123517, 19314899123520), (19448758690310, 19448758690313), (19582887796380, 19582887796383), (19717285672072, 19717285672075),
  (19851951553640, 19851951553643), (19986884683173, 19986884683176), (20122084308524, 20122084308527), (20257549683236, 20257549683239),
  (20393280066477, 20393280066480), (20529274722966, 20529274722969), (20665532922910, 20665532922913), (20802053941933, 20802053941936),
  (20938837061015, 20938837061018), (21075881566425, 21075881566428), (21213186749661, 21213186749664), (21350751907382, 21350751907385),
  (21488576341355, 21488576341358), (21626659358387, 21626659358390), (21765000270271, 21765000270274), (21903598393727, 21903598393730),
  (22042453050343, 22042453050346), (22181563566521, 22181563566524), (22320929273417, 22320929273420), (22460549506895, 22460549506898),
  (22600423607465, 22600423607468), (22740550920234, 22740550920237), (22880930794854, 22880930794857), (23021562585469, 23021562585472),
  (23162445650666, 23162445650669), (23303579353428, 23303579353431), (23444963061079, 23444963061082), (23586596145241, 23586596145244),
  (23728477981785, 23728477981788), (23870607950784, 23870607950787), (24012985436467, 24012985436470), (24155609827176, 24155609827179),
  (24298480515317, 24298480515320), (24441596897322, 24441596897325), (24584958373599, 24584958373602), (24728564348497, 24728564348500),
  (24872414230256, 24872414230259), (25016507430972, 25016507430975), (25160843366554, 25160843366557), (25305421456682, 25305421456685),
  (25450241124771, 25450241124774), (25595301797931, 25595301797934), (25740602906924, 25740602906927), (25886143886135, 25886143886138),
  (26031924173525, 26031924173528), (26177943210603, 26177943210606), (26324200442382, 26324200442385), (26470695317348, 26470695317351),
  (26617427287425, 26617427287428)
]

def supportGridRelative137d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative137d40n128[i.val]!⟩

theorem supportGridValidRelative137d40n128 : supportGridRelative137d40n128.Valid (137/97:ℚ) (137/97:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (273/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2252195505927/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1545792156999/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12252195505927/10000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12252195505927/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(273/80:ℚ)) ⟨12252195505927, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6898993831463/5000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6898993831463/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(273/80:ℚ)) ⟨6898993831463, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (273/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2741339/2210000:ℚ),(3314729133/1547000000:ℚ),(361943/500000:ℚ),(2252195505927/10000000000000:ℚ),(1545792156999/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0250_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000000351/5000000000000:ℚ),(1030643/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0250_0_valid : cap_relativeHlawka330Band2Box0250_0.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0250_0) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0250_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0250_1_valid : cap_relativeHlawka330Band2Box0250_1.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0250_1) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0250_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(1030043/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0250_2_valid : cap_relativeHlawka330Band2Box0250_2.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0250_2) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0250_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(97009/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0250_3_valid : cap_relativeHlawka330Band2Box0250_3.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0250_3) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0250_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4979100096439/5000000000000:ℚ),(1866067/100000000:ℚ),(1866067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0250_4_valid : cap_relativeHlawka330Band2Box0250_4.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0250_4) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0250 : ChartReplay 128 86 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n128 (by decide) (137/97:ℚ) 719300803138610780621227995616164470493752526432927180702559605860617373768115176291889362362807745568130722718057742048147599612057975436419176469725551985255534084479620391908400773276720518699236085789381217923229539229765767359406960069636508609423091761250042193604310040841036848934730388480017381281301892139710416166553714844416126706129971278247535454793499710106337690393545577803185773892469367704448120794693569742120773646478874280269793306849372298922949596547262806259326321883606242761092041708840563988998732590086603221807317203106113530667111165108008572019328017942009218127612685743414953854936490265842183842176212073125929165869210252187550237475646486934913107573453782167722538682213206970324482316721427979299326659139143961997826791115857991091165464481250361216584366115778386373537570626904816748569103940300272488190367547014091732932730044176814647391395847083256707677070904670081839105605194548905914344628653264789386377788828870613758252013405002603541248640279110810731583574268042092010515491756840921179043855005659836038352524924769321146705764161688815829668199603723743872689981255492575369991507297482715032193031528524825951605174029994250055951748067286689612498168974775430513213269073983766004958742899371061970912185421195968811824626608015909813163177546165926503624438905557855731724926634201875815519956521987214572233122339705148380498606062971232144589256574050800258820723274787251467600878989518169528369630085797063144288710137187182755711622735198250605730052856156312314228247685696779032961762059783667879426596257809710789484727836961309707628222855442009139813056825398574577541819511072793908655593407902147053132967500217555366389994408889497317322762797934033493341470523188859195736991264334622916035564369695767485557387217931484936709411487829092517457076054675171278137164936448931074628314027771199878539275805860243621321218818008223698095928570216680466168098370438079981501970944316951022082957637183331913650529993624168614626944670012238852343040484394427928595902667361760281921789984485964832350863162094280789354775092383163703959011649886978514020456499985285258856390036009692257280905394053112330624284566149650265626691253457281632352216507421008 j.val
  caps := ![cap_relativeHlawka330Band2Box0250_0,cap_relativeHlawka330Band2Box0250_1,cap_relativeHlawka330Band2Box0250_2,cap_relativeHlawka330Band2Box0250_3,cap_relativeHlawka330Band2Box0250_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0250_0 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3857121649093012793734977744753549987733705266824091779661633890825436950192873435546027085056404051844346291509932989704087272090424163916775640400304544800998125433503960407223710232050045731403943226952753286354969004006580623694447764111855872 (-490896930501852491460777/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0250_1 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3855166279907501641322256606985916368867734720995341248517557528809788600256633858440332775238838792097879006624598612729848923491743449611922469660739196046287008750588129545943923430975096625738666507672457825747157738180335633995046238528856193 (-490648078930627313820447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0250_2 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3856159293119373018472095616712033199529874826190610033588099525589823273743834405683122532746707219959508097196913503781669025948944754762316985662325982336175168268438751575658588726399247698866388129760249002671126291851094065137419049010958594 (-490774451634180382690149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0250_3 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3856634649617029717025230164924659365448016668207776954530626956011064054379936974810612500188007779888485297837475406629719192212920656275479830348627144402673604618334423078337992787776539891683640337056350608232311083664290000123840327420395649 (-245417478354698780215149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0250_4 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3855930470827213600869125632607763140727491244115237294963688898414746114434529118464217226168405579535669154007458342398917029662960431133773764202874597835104014741828171449151864101267622182170369001197252318410365446429106788138206272207843457 (-981490653697254177/221000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0250_5 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3855825710069209545657518848462936519425248233496083695768033546401156440470170414719215436456123167168353783260111167706191989473398774822486944055935498746179711254085035671684854801856650956599300713615080052601345588407165103687385080811679873 (-122682999138263907829011/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0250_6 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3855628665033331935385847255258651180664559122946879190645149069907700801457365669561453507222306651678837757742604510666753727036639503470059400118551797282907116019979488492601507047972522765990311870762677601619185817935198986408572161300689025 (-490706913748370640940149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0250_7 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3857098884074987829385692988297035774236292982559423375414891831938335432216736145020492484483485963039572883815944886253877935405222201940231889316741846861174073383206937775637505966175934985288469131402793745762809019069086837740544108155343106 (-490894031776080236220447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0250_8 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3856408353877213631467255673197588864217018750672526551922787360914676700520848479699575978541578674204601200878385357226128542602984999335151265959847273519625992402397473627119093324563034346450740021707314784666217649298660737804686954769387778 (-490806149272448887990149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0250_9 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3856225009527241104341187058052527352455110505132995265018801251694530429343615915861617265669111923114396565173955387626859555808371758661609389931473452311357919272874852321992436112942459403301656788083630385404641517466083918742979739686768898 (-490782815306659221640149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0250_10 : ReplayLeaf 86 5 := (decodeReplayLeaf 16 3856022182072597076369757381170377361214854625828395228459917209161537636191566286721636446120676993375718462724256307708149799928130232079736608318500104143250253475901202742014254966283764880614280677091952896245986243651083009706319780397420802 (-490756995502863647161641/110500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0250 : ChartTree 86 5 :=
  .split 1 false
    (.leaf leaf_relativeHlawka330Band2Box0250_0)
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0250_1)
        (.leaf leaf_relativeHlawka330Band2Box0250_2))
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0250_3)
            (.leaf leaf_relativeHlawka330Band2Box0250_4))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0250_5)
            (.leaf leaf_relativeHlawka330Band2Box0250_6)))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0250_7)
            (.leaf leaf_relativeHlawka330Band2Box0250_8))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0250_9)
            (.leaf leaf_relativeHlawka330Band2Box0250_10)))))

private def supportIndex_relativeHlawka330Band2Box0250 {n : ℕ} (start : ℕ) (h : start+n≤86)
    (j : Fin n) : Fin 86 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0250_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0250.support (supportIndex_relativeHlawka330Band2Box0250 0 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0250_through86 : ∀ j : Fin 22, ((model_relativeHlawka330Band2Box0250.support (supportIndex_relativeHlawka330Band2Box0250 64 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0250 : ∀ j, ((model_relativeHlawka330Band2Box0250.support j).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0250 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0250_through64 a
    rwa [hEq] at hValid
  by_cases ht86 : j.val<86
  · let a : Fin 22 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0250 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0250_through86 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0250_0_valid : leaf_relativeHlawka330Band2Box0250_0.Valid model_relativeHlawka330Band2Box0250 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 false false) leaf_relativeHlawka330Band2Box0250_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0250_1_valid : leaf_relativeHlawka330Band2Box0250_1.Valid model_relativeHlawka330Band2Box0250 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0250_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0250_2_valid : leaf_relativeHlawka330Band2Box0250_2.Valid model_relativeHlawka330Band2Box0250 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0250_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0250_3_valid : leaf_relativeHlawka330Band2Box0250_3.Valid model_relativeHlawka330Band2Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0250_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0250_4_valid : leaf_relativeHlawka330Band2Box0250_4.Valid model_relativeHlawka330Band2Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0250_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0250_5_valid : leaf_relativeHlawka330Band2Box0250_5.Valid model_relativeHlawka330Band2Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band2Box0250_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0250_6_valid : leaf_relativeHlawka330Band2Box0250_6.Valid model_relativeHlawka330Band2Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band2Box0250_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0250_7_valid : leaf_relativeHlawka330Band2Box0250_7.Valid model_relativeHlawka330Band2Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0250_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0250_8_valid : leaf_relativeHlawka330Band2Box0250_8.Valid model_relativeHlawka330Band2Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0250_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0250_9_valid : leaf_relativeHlawka330Band2Box0250_9.Valid model_relativeHlawka330Band2Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0250_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0250_10_valid : leaf_relativeHlawka330Band2Box0250_10.Valid model_relativeHlawka330Band2Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0250_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0250 : tree_relativeHlawka330Band2Box0250.Valid model_relativeHlawka330Band2Box0250 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0250_0_valid,⟨⟨leaf_relativeHlawka330Band2Box0250_1_valid,leaf_relativeHlawka330Band2Box0250_2_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0250_3_valid,leaf_relativeHlawka330Band2Box0250_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0250_5_valid,leaf_relativeHlawka330Band2Box0250_6_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0250_7_valid,leaf_relativeHlawka330Band2Box0250_8_valid⟩,⟨leaf_relativeHlawka330Band2Box0250_9_valid,leaf_relativeHlawka330Band2Box0250_10_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0250 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0250.orders model_relativeHlawka330Band2Box0250.signs := by
    simpa only [model_relativeHlawka330Band2Box0250,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0250.orders model_relativeHlawka330Band2Box0250.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0250.orders model_relativeHlawka330Band2Box0250.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0250.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0250_0_valid
    · exact cap_relativeHlawka330Band2Box0250_1_valid
    · exact cap_relativeHlawka330Band2Box0250_2_valid
    · exact cap_relativeHlawka330Band2Box0250_3_valid
    · exact cap_relativeHlawka330Band2Box0250_4_valid
  have hExtra : model_relativeHlawka330Band2Box0250.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0250.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0250,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0250.signs i (model_relativeHlawka330Band2Box0250.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0250 p (273/80 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n128,support_relativeHlawka330Band2Box0250,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0250 valid_relativeHlawka330Band2Box0250
private def cap_relativeHlawka330Band2Box0251_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0251_3_valid : cap_relativeHlawka330Band2Box0251_3.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0251_3) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0251_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(97009/50000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0251_4_valid : cap_relativeHlawka330Band2Box0251_4.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0251_4) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0251_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(1030643/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0251_7_valid : cap_relativeHlawka330Band2Box0251_7.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0251_7) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0251_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(1030043/100000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0251_8_valid : cap_relativeHlawka330Band2Box0251_8.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0251_8) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0251 : ChartReplay 128 69 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n128 (by decide) (137/97:ℚ) 10988728530442015681269995828385844721950457207078806596907214757526582861696471860501162592242499350263741287653392660739633561764487703771112525480504917642994581145472232156161832669516879089899900766119112725210334666985151177725858111097337409367933037442983010404779620883417889756598337038092075695848661083737667447009946396663876755538345429450114048771250495515621051011224526401636646007139510150682554708038576508618727027959549422872064974315200480742763430839939068562091582490761957488853233144293769229738942907560012570166132414732888469787321958862323067743404760257990099770681519049186638279881858961258877826059250076679952459430737608450797327724238437711425124447807062469560831725714751206132655728740925019963345743463020552400413110268487173637178249982056037159382752808261949096631162204404812764338963370122794632547354372934017314488462928750173718393594907136264050341042822362962677647502923494862062284469297457847726075801861288345953293286453429315389330755836162429824400634538274459192197910327605924565064853909948291717326569197354297148582845238632404903323404655999539097141560823989096047573156599297275410299602543485276361976053036710380558575871249631619418111877172007836951487666661560086959969110805663923893718071061701104624322921714751591834893615984765687802998181612203177434528403322475454186719113245252331588273077106498540824988158648104864049512311342081175077447749218065485648443200499416371569121597106519065410869766386750220025652949508504623359377264520430338312825511095854944131053579997270550029262377933825132997674309517598251743921458244232336714631929301146530589451642086196978494037741777238739710661319528513148056692226437579837641756700977351358094065114844287181639455833352078660326285948358462678814299898152 j.val
  caps := ![cap_relativeHlawka330Band2Box0250_1,cap_relativeHlawka330Band2Box0250_0,cap_relativeHlawka330Band2Box0250_3,cap_relativeHlawka330Band2Box0251_3,cap_relativeHlawka330Band2Box0251_4,cap_relativeHlawka330Band2Box0250_4,cap_relativeHlawka330Band2Box0250_2,cap_relativeHlawka330Band2Box0251_7,cap_relativeHlawka330Band2Box0251_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0251_0 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3857028453172540121254467576924108877261070099250548657960315867458975651134450020809233320893297374324635263977029236777843309478917881228541009551394405510631235701498491600524917657226170468914729538842656796160931177473252028641799840573264001 (-122721269953125317592657/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0251_1 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3857146706240998117258762622992437266389902554784911405156660589403164512381299502452645017861749592389827671690407737486751010844680626314415866830927535075058763079628357280756519364870828850019743566644395094361076560481215644823228112167735554 (-490900123252633748740149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0251_2 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3857034443966757642366760799577473187323285755598094909998732236077430692095014788822899558321738031087284785141499130808713655086854477886987909734517366697228144399084807935762035812123133624031081352990293947324423817943342343640767121757016322 (-490885828137933890370447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0251_3 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3851028594623379838531676121747842775206266448894289099368891032074774521378539840382721792849865748837852007631720809451436193610715422983654813641596646504193587064383151268894236509919387503331938649014094567076992171635400394802545139949474050 (-490121464461578138820447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0251_4 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3855758092235351606999823874029985447744119650055458787231996031497264501410897141669090214824936056258193660715034565046487927640765237762816156293911444448745725561816672669138404469031989320447135893958700042558808382998985855571847890259554434 (-122680846303539393491511/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0251_5 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3856264783191456075050394832636406734087789743144795652980884695344914317264156309678275789607989723901346604907845053719249569292694777344539854953707656144977760128258668211406752783143548552990179564373308393239223130475767620177701183656611970 (-98157573995539477315179/22100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0251_6 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3855180970376799082810371330493199625793190392559276736945337266522041881803893809471431558633177449451445508242561903895037750750096323579543918734418768160206111274012438619963601718443292660659643465021226751207832181452767553021968884008194310 (-490649940929217473970447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0251_7 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3857113209887245428723048698226235279065372945097047686364522237162304557511121898750878768677799356672901061547751813068433776465355945509457629077050411101579071783428825396709957442878168436551893896901500285475830550931062491387860508663058690 (-490895862888440201590149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0251_8 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3856224149978505409018711021465371906874682317697589775209746561176894969910361345780462842098177726827513710308099144686842943446457448755742733885504386411240381206529739572998661068021383091532277653106504217328365374685676031415963462365167746 (-245391352588775039442873/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0251_9 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3854630937326880667205494102906726996300699065123700415888135720950008174284846589765921153693648077404851951235793030165138542658145628322491143791194697891499453954131203643204615492360165313656745347047464679761873265781564095454318059108405510 (-245289966681424486465149/55250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0251 : ChartTree 69 9 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band2Box0251_0)
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0251_1)
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band2Box0251_2)
              (.leaf leaf_relativeHlawka330Band2Box0251_3)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0251_4)
            (.leaf leaf_relativeHlawka330Band2Box0251_5)))
        (.leaf leaf_relativeHlawka330Band2Box0251_6))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0251_7)
          (.leaf leaf_relativeHlawka330Band2Box0251_8))
        (.leaf leaf_relativeHlawka330Band2Box0251_9)))

private def supportIndex_relativeHlawka330Band2Box0251 {n : ℕ} (start : ℕ) (h : start+n≤69)
    (j : Fin n) : Fin 69 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0251_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0251.support (supportIndex_relativeHlawka330Band2Box0251 0 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0251_through69 : ∀ j : Fin 5, ((model_relativeHlawka330Band2Box0251.support (supportIndex_relativeHlawka330Band2Box0251 64 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0251 : ∀ j, ((model_relativeHlawka330Band2Box0251.support j).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0251 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0251_through64 a
    rwa [hEq] at hValid
  by_cases ht69 : j.val<69
  · let a : Fin 5 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0251 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0251_through69 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0251_0_valid : leaf_relativeHlawka330Band2Box0251_0.Valid model_relativeHlawka330Band2Box0251 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0251) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band2Box0251_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0251_1_valid : leaf_relativeHlawka330Band2Box0251_1.Valid model_relativeHlawka330Band2Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0251_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0251_2_valid : leaf_relativeHlawka330Band2Box0251_2.Valid model_relativeHlawka330Band2Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band2Box0251_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0251_3_valid : leaf_relativeHlawka330Band2Box0251_3.Valid model_relativeHlawka330Band2Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0251_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0251_4_valid : leaf_relativeHlawka330Band2Box0251_4.Valid model_relativeHlawka330Band2Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0251_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0251_5_valid : leaf_relativeHlawka330Band2Box0251_5.Valid model_relativeHlawka330Band2Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0251_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0251_6_valid : leaf_relativeHlawka330Band2Box0251_6.Valid model_relativeHlawka330Band2Box0251 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0251) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0251_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0251_7_valid : leaf_relativeHlawka330Band2Box0251_7.Valid model_relativeHlawka330Band2Box0251 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0251) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0251_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0251_8_valid : leaf_relativeHlawka330Band2Box0251_8.Valid model_relativeHlawka330Band2Box0251 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0251) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0251_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0251_9_valid : leaf_relativeHlawka330Band2Box0251_9.Valid model_relativeHlawka330Band2Box0251 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0251) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0251_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0251 : tree_relativeHlawka330Band2Box0251.Valid model_relativeHlawka330Band2Box0251 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0251_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0251_1_valid,⟨leaf_relativeHlawka330Band2Box0251_2_valid,leaf_relativeHlawka330Band2Box0251_3_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0251_4_valid,leaf_relativeHlawka330Band2Box0251_5_valid⟩⟩,leaf_relativeHlawka330Band2Box0251_6_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0251_7_valid,leaf_relativeHlawka330Band2Box0251_8_valid⟩,leaf_relativeHlawka330Band2Box0251_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0251 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0251.orders model_relativeHlawka330Band2Box0251.signs := by
    simpa only [model_relativeHlawka330Band2Box0251,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0251.orders model_relativeHlawka330Band2Box0251.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0251.orders model_relativeHlawka330Band2Box0251.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0251.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0250_1_valid
    · exact cap_relativeHlawka330Band2Box0250_0_valid
    · exact cap_relativeHlawka330Band2Box0250_3_valid
    · exact cap_relativeHlawka330Band2Box0251_3_valid
    · exact cap_relativeHlawka330Band2Box0251_4_valid
    · exact cap_relativeHlawka330Band2Box0250_4_valid
    · exact cap_relativeHlawka330Band2Box0250_2_valid
    · exact cap_relativeHlawka330Band2Box0251_7_valid
    · exact cap_relativeHlawka330Band2Box0251_8_valid
  have hExtra : model_relativeHlawka330Band2Box0251.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0251.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0251,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0251.signs i (model_relativeHlawka330Band2Box0251.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0251 p (273/80 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n128,support_relativeHlawka330Band2Box0251,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0251 valid_relativeHlawka330Band2Box0251
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (273/80 : ℝ)≤p) (hb : p≤(137/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0250 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0251 p ha hb X h he ht

#print axioms solution
