-- Prove2me | solution 1 for Hlawka330.b3r73
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:41:44.648463+00:00
-- url     : https://prove2.me/submissions/39d48426-7d10-481f-9586-6a468518b42e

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

def gridExponentsRelative1117d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219670034106, 10219670034109), (10440701214695, 10440701214698), (10663081160180, 10663081160183),
  (10886797785300, 10886797785303), (11111839289760, 11111839289763), (11338194147465, 11338194147468), (11565851096312, 11565851096315),
  (11794799128498, 11794799128501), (12025027481316, 12025027481319), (12256525628405, 12256525628408), (12489283271429, 12489283271432),
  (12723290332152, 12723290332155), (12958536944891, 12958536944894), (13195013449326, 13195013449329), (13432710383641, 13432710383644),
  (13671618477973, 13671618477976), (13911728648163, 13911728648166), (14153031989785, 14153031989788), (14395519772432, 14395519772435),
  (14639183434258, 14639183434261), (14884014576748, 14884014576751), (15130004959713, 15130004959716), (15377146496496, 15377146496499),
  (15625431249373, 15625431249376), (15874851425147, 15874851425150), (16125399370917, 16125399370920), (16377067570017, 16377067570020),
  (16629848638121, 16629848638124), (16883735319491, 16883735319494), (17138720483380, 17138720483383), (17394797120568, 17394797120571),
  (17651958340031, 17651958340034), (17910197365733, 17910197365736), (18169507533542, 18169507533545), (18429882288253, 18429882288256),
  (18691315180727, 18691315180730), (18953799865125, 18953799865128), (19217330096248, 19217330096251), (19481899726966, 19481899726969),
  (19747502705739, 19747502705742), (20014133074226, 20014133074229), (20281784964972, 20281784964975), (20550452599175, 20550452599178),
  (20820130284530, 20820130284533), (21090812413146, 21090812413149), (21362493459525, 21362493459528), (21635167978616, 21635167978619),
  (21908830603926, 21908830603929), (22183476045695, 22183476045698), (22459099089129, 22459099089132), (22735694592686, 22735694592689),
  (23013257486418, 23013257486421), (23291782770369, 23291782770372), (23571265513010, 23571265513013), (23851700849737, 23851700849740),
  (24133083981401, 24133083981404), (24415410172892, 24415410172895), (24698674751762, 24698674751765), (24982873106884, 24982873106887),
  (25268000687157, 25268000687160), (25554053000248, 25554053000251), (25841025611363, 25841025611366), (26128914142063, 26128914142066),
  (26417714269109, 26417714269112)
]

def supportGridRelative1117d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1117d320n64[i.val]!⟩

theorem supportGridValidRelative1117d320n64 : supportGridRelative1117d320n64.Valid (1117/797:ℚ) (1117/797:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (279/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (109939625789/500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (7519981089/50000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (609939625789/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(609939625789/500000000000:ℚ)) (y:=(2:ℚ)) (p:=(279/80:ℚ)) ⟨609939625789, 500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (685139436679/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(685139436679/500000000000:ℚ)) (y:=(3:ℚ)) (p:=(279/80:ℚ)) ⟨685139436679, 500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (279/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(813619067/641700000:ℚ),(374360241/178250000:ℚ),(727283/1000000:ℚ),(109939625789/500000000000:ℚ),(7519981089/50000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0730_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(40633/25000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0730_0_valid : cap_relativeHlawka330Band3Box0730_0.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0730_0) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0730_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(3249/2000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0730_1_valid : cap_relativeHlawka330Band3Box0730_1.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0730_1) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0730_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(40633/25000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0730_2_valid : cap_relativeHlawka330Band3Box0730_2.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0730_2) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0730_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(827881/50000000:ℚ),(3249/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0730_3_valid : cap_relativeHlawka330Band3Box0730_3.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0730_3) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0730_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0730_4_valid : cap_relativeHlawka330Band3Box0730_4.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0730_4) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0730_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(827881/50000000:ℚ),(90869/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0730_5_valid : cap_relativeHlawka330Band3Box0730_5.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0730_5) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0730_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(90869/10000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0730_6_valid : cap_relativeHlawka330Band3Box0730_6.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0730_6) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0730_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0730_7_valid : cap_relativeHlawka330Band3Box0730_7.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0730_7) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0730 : ChartReplay 64 54 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1117d320n64 (by decide) (1117/797:ℚ) 261896685660380458524453814899691235061790629085715309893883739860854996890169389112896360679901951657776745020129658890396600561662354337771007078988122020776161749488798743738243927515843421697896772743159232605948078595229871595786582094802117919188517049270530344039039587430171210676555666776036180627594954312465359036082997774356041286745310433082966066532504326531986707627750521625128420121149925437126180630502458143378184683342374540430126776879650662127116892977247621953352170575842089587416399754021917192152393672539293288904776496454294255520447217403786369847369855640343857511784870014367293121563821568581466068882551251927750631933732828868941580246407400220711499602703198615403767245199788217486123685207957569496929258230576583880525677349340849496982614055585666523075427595323038548932377811879148396725237751295833071958583039893410711655868112662478681601187517869923215038895563640782239491489965054871656899789944552802736582330009286294478647861679307786642825129487728141945535474861672576684405612518361243157374647205267340058205941678188460958821658353440917147076007606847567778996709373262872313851706026511006100146875464660847935532988656086837772790455326177110729194079457802507175053161386633036572180099317688079119333711453821048960207845597863987387902085611320672485238325726844977233875015194636618203422925276310715982603217421941668076941162377915570 j.val
  caps := ![cap_relativeHlawka330Band3Box0730_0,cap_relativeHlawka330Band3Box0730_1,cap_relativeHlawka330Band3Box0730_2,cap_relativeHlawka330Band3Box0730_3,cap_relativeHlawka330Band3Box0730_4,cap_relativeHlawka330Band3Box0730_5,cap_relativeHlawka330Band3Box0730_6,cap_relativeHlawka330Band3Box0730_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0730_0 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4000180095898468525038592704966336600844910978857078300109050476231136446383684841997693680286454280902618595252794260135697251607015069437850125532775827669134547863398711755052779972150625925483928933464661880809221490211886989867734403714736384 (-32849878941334623220889/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0730_1 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3993326444985654420643843953133170090857701385245912402755688784620803723697203334026326614796255241526285743598261564440998463497505301404420876699308794683006733823553105968648164441412694870629222831619726823612584048573037854215595025145880832 (-163967981180525863284831/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0730_2 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3994558516933717121675960987744795685960175680047806752532058566565583481836790316512060727188912646241368013087993782058204822382780693914085293593492870547423760148627181163238102204823165533173920437478339899673510277956650194741972415362982144 (-3280371352320921251/713000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0730_3 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3999818486350141929086894369554404852638724848069835678657074080178968861507015512534897802237286785955760988993617417620176683789867582232719703960395541126037424585035426207537174193922681311492347547498079809869255417362479297462305918129848448 (-82117274391703874417627/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0730_4 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3993629318703723395535162632872759437330916948513908410543510576018863559962919823875730535736494409975198280378828723335149146399509295855771799739418870555842185971996178588735371121573222330678558393334999489334267079600877475080902778231656576 (-16398041567060825719/3565000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0730_5 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3998332014023305185236544341862579412862807128468037864555405009092581130916309053896791994706125069715805925991079903881583934227643577776267884791604933002351853181152626234334458779252754893002522425991650606335372180423896746598237219143639300 (-32834702236147247923017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0730_6 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4000064030772245864638181545345172791184113137208205725733129055649796966327682711162235879973615234105472462273821578562571248490746051557453810579110209819988351922423374039369311594097091782264377968752931664785309388346282967194749418882777218 (-16424462923816053222547/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0730_7 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3995857190885314825388741175960934524376485053722431242924263543234696772052184909400341367759585508177398281640491481506014636886856567187064549608662168239090233738175490571599566479931298895852522324404305916298646802723957969221090762050879618 (-16407189488200286382483/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0730_8 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3996984554169236749515782345185682239986191308621994738623365093471471354676490363212872755839031371345133196255323892535806059234673976423126850829304699813193233321173249301203352253037661376025312466512484494492323838150843780328022572980703362 (-16411818391411129945983/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0730_9 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4000329006205159032067736320245857578518090271203767374078322086950483740724971842495652083825319622744854447500394479101800927858039979762462248319093205823318776615815003285688941573621556353160224090861519453715537812979429386184824552960385287 (-32851101868858225049/7130000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0730 : ChartTree 54 8 :=
  .split 1 false
    (.split 0 true
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0730_0)
              (.leaf leaf_relativeHlawka330Band3Box0730_1))
            (.leaf leaf_relativeHlawka330Band3Box0730_2))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0730_3)
            (.leaf leaf_relativeHlawka330Band3Box0730_4)))
        (.leaf leaf_relativeHlawka330Band3Box0730_5))
      (.split 2 true
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0730_6)
          (.leaf leaf_relativeHlawka330Band3Box0730_7))
        (.leaf leaf_relativeHlawka330Band3Box0730_8)))
    (.leaf leaf_relativeHlawka330Band3Box0730_9)

private theorem support_relativeHlawka330Band3Box0730 : ∀ j, ((model_relativeHlawka330Band3Box0730.support j).witness).Valid supportGridRelative1117d320n64 (1117/797:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0730_0_valid : leaf_relativeHlawka330Band3Box0730_0.Valid model_relativeHlawka330Band3Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0730_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0730_1_valid : leaf_relativeHlawka330Band3Box0730_1.Valid model_relativeHlawka330Band3Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0730_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0730_2_valid : leaf_relativeHlawka330Band3Box0730_2.Valid model_relativeHlawka330Band3Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0730_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0730_3_valid : leaf_relativeHlawka330Band3Box0730_3.Valid model_relativeHlawka330Band3Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0730_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0730_4_valid : leaf_relativeHlawka330Band3Box0730_4.Valid model_relativeHlawka330Band3Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0730_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0730_5_valid : leaf_relativeHlawka330Band3Box0730_5.Valid model_relativeHlawka330Band3Box0730 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0730) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0730_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0730_6_valid : leaf_relativeHlawka330Band3Box0730_6.Valid model_relativeHlawka330Band3Box0730 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0730) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0730_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0730_7_valid : leaf_relativeHlawka330Band3Box0730_7.Valid model_relativeHlawka330Band3Box0730 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0730) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0730_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0730_8_valid : leaf_relativeHlawka330Band3Box0730_8.Valid model_relativeHlawka330Band3Box0730 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0730) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0730_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0730_9_valid : leaf_relativeHlawka330Band3Box0730_9.Valid model_relativeHlawka330Band3Box0730 ((tailRatioRanges (1/4:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0730) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 false true) leaf_relativeHlawka330Band3Box0730_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0730 : tree_relativeHlawka330Band3Box0730.Valid model_relativeHlawka330Band3Box0730 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0730_0_valid,leaf_relativeHlawka330Band3Box0730_1_valid⟩,leaf_relativeHlawka330Band3Box0730_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0730_3_valid,leaf_relativeHlawka330Band3Box0730_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0730_5_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0730_6_valid,leaf_relativeHlawka330Band3Box0730_7_valid⟩,leaf_relativeHlawka330Band3Box0730_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0730_9_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0730 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(1117/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0730.orders model_relativeHlawka330Band3Box0730.signs := by
    simpa only [model_relativeHlawka330Band3Box0730,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0730.orders model_relativeHlawka330Band3Box0730.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0730.orders model_relativeHlawka330Band3Box0730.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0730.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0730_0_valid
    · exact cap_relativeHlawka330Band3Box0730_1_valid
    · exact cap_relativeHlawka330Band3Box0730_2_valid
    · exact cap_relativeHlawka330Band3Box0730_3_valid
    · exact cap_relativeHlawka330Band3Box0730_4_valid
    · exact cap_relativeHlawka330Band3Box0730_5_valid
    · exact cap_relativeHlawka330Band3Box0730_6_valid
    · exact cap_relativeHlawka330Band3Box0730_7_valid
  have hExtra : model_relativeHlawka330Band3Box0730.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0730.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0730,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0730.signs i (model_relativeHlawka330Band3Box0730.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0730 p (279/80 : ℝ) (1117/320:ℚ) (1117/797:ℚ) supportGridRelative1117d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1117d320n64,support_relativeHlawka330Band3Box0730,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0730 valid_relativeHlawka330Band3Box0730
private def cap_relativeHlawka330Band3Box0731_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(28989/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0731_0_valid : cap_relativeHlawka330Band3Box0731_0.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0731_0) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0731_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499582675969/2500000000000:ℚ),(74019/25000000:ℚ),(6501/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0731_2_valid : cap_relativeHlawka330Band3Box0731_2.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0731_2) (p:=(279/80:ℚ)) (caps:=![⟨(157968891/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0731_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999666141167/2000000000000:ℚ),(74019/25000000:ℚ),(28987/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0731_3_valid : cap_relativeHlawka330Band3Box0731_3.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0731_3) (p:=(279/80:ℚ)) (caps:=![⟨(157968891/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(157968891/2500000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(157968891/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0731_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1999332312417/2000000000000:ℚ),(296063/100000000:ℚ),(296063/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0731_4_valid : cap_relativeHlawka330Band3Box0731_4.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0731_4) (p:=(279/80:ℚ)) (caps:=![⟨(157968891/2500000000000:ℚ),(157968891/2500000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(157968891/2500000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0731 : ChartReplay 64 111 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1117d320n64 (by decide) (1117/797:ℚ) 241083715199997765391595424660794574190587032391185086136700326400111073452389984857333777107475190789960458825685352543152516039535105043024521627878290358611676006246511042455153371593341243006420880195983080973114012256890496167677539131379269852803816352203792432794729388641305523988478986999884038583298478802278016300667742404315714769334847363434882627740030630135099411989659877757742205504904714113822983034195579529885665759136824435881154609860569740020576206921201157556768813317651146242282628982732425876085602268247007366969409219850562446858187186674785985298879124782773183535071771146238327930357088433553275081467148845516530913535307090522112257471363024995969121395210140192325525211355014277736860787144881722016997001269231563088548760557665507996445088853651372398092627949721732971837813702074143740290510988305596711184113509409663834104722500257917850468683259898257159741095590026016327689745842192437024825242538686240146014555646886826488874254830291822392361329055384094222334075927569374609583757283874124305468554721048611433937114074406376558684416005643302266828466627507295283405304020151818165875542930739122178970271803479925757198439012621157920624354076141445594705630797319136349620924551069758527202305555456369225478561172176095079432298472831477653759850227253981520167096704993882780285244755611495819847310744226934212606832304158142250944147657686854130045635143230735896010678785410937612552165176311034219944213687133265101736627396966496437394836856254440745286713425159610873509096025969535778983764679014571836148709817087859110783738545272538353062749073080239055247327067157253825258801284766662867622897243453471418320898652869939880415872939740961628638743999601499927441818284579839611175770424573627362653656023984767075956377601801997338067280928075837850175437001482532699396875794336647526257608487395053696125568629003508747253087911142829295845468211287157071245585000595040521159421801471009447308519069996547782640051860964884471919854814182776709579420453844574421777786509447665461840279348034042564836531504759783825483062559038543013257822137902389544373565311775160075546715809162376791729404882119065239665530001525644264673214024953553568763933278327544738973253667057774832485616501611238029565316088202056658716895918503024571678357828440495635629607896226487882121054467749563686794513851052605244523430791015846982437367157735129152879132267077580629629421514596773648887558261682659572090878499597434952344186449189123263366088469860157639852015879191847007882983494236917623816299625308793733182483509881446717566751614451902458530598259039580346031306331358177815555518800645982620981821122754543229329443382597614677397202381425900690660190408757432843692194683786029214158153615226721684021228066814698659891255901503801123715901376038321699030751503833912280505794530660496128655659045474860 j.val
  caps := ![cap_relativeHlawka330Band3Box0731_0,cap_relativeHlawka330Band3Box0730_0,cap_relativeHlawka330Band3Box0731_2,cap_relativeHlawka330Band3Box0731_3,cap_relativeHlawka330Band3Box0731_4,cap_relativeHlawka330Band3Box0730_1,cap_relativeHlawka330Band3Box0730_3,cap_relativeHlawka330Band3Box0730_4,cap_relativeHlawka330Band3Box0730_5,cap_relativeHlawka330Band3Box0730_6,cap_relativeHlawka330Band3Box0730_2,cap_relativeHlawka330Band3Box0730_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0731_0 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999271240321880653287780463639734651901234878198273766616873023544161823605982628156896425169954776593060751464956299677158841527160826104114923144772910734889094786136071326834877921291687369963646538802798207782804213907924149780421814076727425 (-16421207666924284081389/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_1 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999015407361881214711715788963101342634103987549758875106480903722259589820810601028361669706285668906036365059976804586104995995798451467427729040761440791576354374134035626450227516395410528331514220421508767764716528369471255342172837599338754 (-16420157383135763835889/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_2 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3998789319997516922594842657501399199490451167848798563842031219517742938840339138387571780542223826727858334303055972338824337779589490465834217729851101263576452128336891667553690715065083427530850032923789930121591902736358763803239851466252546 (-32838457902497948028111/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_3 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999993391494348138950861070596347846627845013851798688395598343362205289881031554291928847522252357808129693286310761751522757630469652033443790254822507033086957369978371641102935730507849320467409468221096728880556150503702600132776053944860803 (-5132553999996781251599/1114062500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_4 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 4000315045049940302773571363711051554698552883482678867101512756881518918395619729936478336926301046463245259946528423093021063088334557201254823050590389831275288340330112847845486770623680482617270717560017508678781867505612619225194968196931844 (-41063733924807169308271/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_5 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3996671496100998938419662684366683644835370732881351842600883391323437125093883351590429784956085158365404422219133336440289275645168783880676992659577029375601442399206840066762914013072404397892445955669268978304714767332096911237030476320432385 (-82052664846693944287307/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_6 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999716799130040500676015016347639080184363531327927366272403667638214098460429990632007087627833574598006054313338817629888559476300655889252398672637688092627747724453971925219080450525384214162369920606427589476048192520342411485330491551342849 (-164230369567761126343721/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_7 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3996573689873672951349503363876232603720692861470062081153359197809143061043227586556695897417726892950442405918936858816682742623424429546453572308234138486978100945810776901145854255321823730857709771271104398837283113293618140259549802255180033 (-32820263052171697268889/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_8 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999885453010715299116469482898947792283273632071898666398705276520038297090949853296770993637956838407066692931288610914826261114479487083925226260294611793318430903039806054168162005084270439530161542310022447157570002208252855209040275022581888 (-41059324415773265659819/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_9 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999346281531182365050854872243659865614686223255396872235466214499549451375096704391968592956892554125265330368575111503529564027624103295252547508910955198690431890865917822766172100093113164437930095621622574193379559216298565840324258571473024 (-164215160093436934354831/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_10 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3998082041622866880442478652362389360896217860741524606939283866041940308006510040212042723316190974327990825419609097339179825424656310373784003281481718960695612536336491867122007624988556363246020428573506806482699876746031131417948432327860486 (-164163248363745272895253/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_11 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999920981025115553120793007606643965868759013323459431501831169343644151027977624026800792852232818641769787609038852794721038410162616125757671677991846506504126121948529791710941927453466451400106895754471440261347631666201809563859617600069889 (-16423875376967610155483/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_12 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999875164472820771812945289287165683308203534845514618486542967213508520899514433870257333052284850526373619209255949096408210995643757283461682075173484766909310080689750916883330867644186009412023580996865679039153364580395352369082634539720966 (-16423687277511112350483/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_13 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999402881513066971350663612005952557272060224328133443626723154899610386654550150703817273665094963710473773100809425213493538213844339288064013546366749800651429759857822158923431805117383990420542478422973187467721912289165162296251758845866114 (-32843496761631708369761/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_14 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3996144462491487579931075752822904123656043988882449337535879618399569648493122010797206121807056152961851163400529242346153903982681900566837703463871967334822095077901984513362443423940467998065139457269655237702457824709774045197041432891601026 (-164083689081078959844529/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_15 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999718127523540442343329510469486397930722656664053116334277409233647922654780863215504813713330444250385515010162476472889518217716645456463018944097862096683098041559379246032106373537676173082617961703536075542305408731593907999229150635438210 (-164230427579295921760169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_16 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3999218938083672827519718060545314337306055880013137238665221582171079485856278296279794192403772416084968702199582933666567460096961303249580713188131465908491990004325548312488985081159218716064749431765383537346154404268257095264558269479243906 (-32841985652288007481983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0731_17 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 4000243806692620009930620040120390737877630872293622933451741218084971296556429470561948494749765702723563008066632139533703526663833129901544652026385091129738975580079653092873214823220746756461062232223351500820672077001839130393030128893518091 (-32850402201625040712983/7130000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0731 : ChartTree 111 12 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0731_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0731_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band3Box0731_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band3Box0731_3)
                      (.leaf leaf_relativeHlawka330Band3Box0731_4)))))
              (.leaf leaf_relativeHlawka330Band3Box0731_5))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0731_6)
              (.leaf leaf_relativeHlawka330Band3Box0731_7)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0731_8)
              (.leaf leaf_relativeHlawka330Band3Box0731_9))
            (.leaf leaf_relativeHlawka330Band3Box0731_10)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0731_11)
          (.leaf leaf_relativeHlawka330Band3Box0731_12)))
      (.split 1 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0731_13)
            (.leaf leaf_relativeHlawka330Band3Box0731_14))
          (.leaf leaf_relativeHlawka330Band3Box0731_15))
        (.leaf leaf_relativeHlawka330Band3Box0731_16)))
    (.leaf leaf_relativeHlawka330Band3Box0731_17)

private def supportIndex_relativeHlawka330Band3Box0731 {n : ℕ} (start : ℕ) (h : start+n≤111)
    (j : Fin n) : Fin 111 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0731_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0731.support (supportIndex_relativeHlawka330Band3Box0731 0 (by decide) j)).witness).Valid supportGridRelative1117d320n64 (1117/797:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0731_through111 : ∀ j : Fin 47, ((model_relativeHlawka330Band3Box0731.support (supportIndex_relativeHlawka330Band3Box0731 64 (by decide) j)).witness).Valid supportGridRelative1117d320n64 (1117/797:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0731 : ∀ j, ((model_relativeHlawka330Band3Box0731.support j).witness).Valid supportGridRelative1117d320n64 (1117/797:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0731 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0731_through64 a
    rwa [hEq] at hValid
  by_cases ht111 : j.val<111
  · let a : Fin 47 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0731 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0731_through111 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0731_0_valid : leaf_relativeHlawka330Band3Box0731_0.Valid model_relativeHlawka330Band3Box0731 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0731_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_1_valid : leaf_relativeHlawka330Band3Box0731_1.Valid model_relativeHlawka330Band3Box0731 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0731_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_2_valid : leaf_relativeHlawka330Band3Box0731_2.Valid model_relativeHlawka330Band3Box0731 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0731_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_3_valid : leaf_relativeHlawka330Band3Box0731_3.Valid model_relativeHlawka330Band3Box0731 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0731_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_4_valid : leaf_relativeHlawka330Band3Box0731_4.Valid model_relativeHlawka330Band3Box0731 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0731_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_5_valid : leaf_relativeHlawka330Band3Box0731_5.Valid model_relativeHlawka330Band3Box0731 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0731_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_6_valid : leaf_relativeHlawka330Band3Box0731_6.Valid model_relativeHlawka330Band3Box0731 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0731_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_7_valid : leaf_relativeHlawka330Band3Box0731_7.Valid model_relativeHlawka330Band3Box0731 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0731_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_8_valid : leaf_relativeHlawka330Band3Box0731_8.Valid model_relativeHlawka330Band3Box0731 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0731_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_9_valid : leaf_relativeHlawka330Band3Box0731_9.Valid model_relativeHlawka330Band3Box0731 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0731_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_10_valid : leaf_relativeHlawka330Band3Box0731_10.Valid model_relativeHlawka330Band3Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0731_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_11_valid : leaf_relativeHlawka330Band3Box0731_11.Valid model_relativeHlawka330Band3Box0731 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0731_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_12_valid : leaf_relativeHlawka330Band3Box0731_12.Valid model_relativeHlawka330Band3Box0731 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0731_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_13_valid : leaf_relativeHlawka330Band3Box0731_13.Valid model_relativeHlawka330Band3Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0731_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_14_valid : leaf_relativeHlawka330Band3Box0731_14.Valid model_relativeHlawka330Band3Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0731_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_15_valid : leaf_relativeHlawka330Band3Box0731_15.Valid model_relativeHlawka330Band3Box0731 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0731_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_16_valid : leaf_relativeHlawka330Band3Box0731_16.Valid model_relativeHlawka330Band3Box0731 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0731_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0731_17_valid : leaf_relativeHlawka330Band3Box0731_17.Valid model_relativeHlawka330Band3Box0731 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0731) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band3Box0731_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0731 : tree_relativeHlawka330Band3Box0731.Valid model_relativeHlawka330Band3Box0731 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0731_0_valid,⟨leaf_relativeHlawka330Band3Box0731_1_valid,⟨leaf_relativeHlawka330Band3Box0731_2_valid,⟨leaf_relativeHlawka330Band3Box0731_3_valid,leaf_relativeHlawka330Band3Box0731_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0731_5_valid⟩,⟨leaf_relativeHlawka330Band3Box0731_6_valid,leaf_relativeHlawka330Band3Box0731_7_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0731_8_valid,leaf_relativeHlawka330Band3Box0731_9_valid⟩,leaf_relativeHlawka330Band3Box0731_10_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0731_11_valid,leaf_relativeHlawka330Band3Box0731_12_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0731_13_valid,leaf_relativeHlawka330Band3Box0731_14_valid⟩,leaf_relativeHlawka330Band3Box0731_15_valid⟩,leaf_relativeHlawka330Band3Box0731_16_valid⟩⟩,leaf_relativeHlawka330Band3Box0731_17_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0731 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(1117/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0731.orders model_relativeHlawka330Band3Box0731.signs := by
    simpa only [model_relativeHlawka330Band3Box0731,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0731.orders model_relativeHlawka330Band3Box0731.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0731.orders model_relativeHlawka330Band3Box0731.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0731.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0731_0_valid
    · exact cap_relativeHlawka330Band3Box0730_0_valid
    · exact cap_relativeHlawka330Band3Box0731_2_valid
    · exact cap_relativeHlawka330Band3Box0731_3_valid
    · exact cap_relativeHlawka330Band3Box0731_4_valid
    · exact cap_relativeHlawka330Band3Box0730_1_valid
    · exact cap_relativeHlawka330Band3Box0730_3_valid
    · exact cap_relativeHlawka330Band3Box0730_4_valid
    · exact cap_relativeHlawka330Band3Box0730_5_valid
    · exact cap_relativeHlawka330Band3Box0730_6_valid
    · exact cap_relativeHlawka330Band3Box0730_2_valid
    · exact cap_relativeHlawka330Band3Box0730_7_valid
  have hExtra : model_relativeHlawka330Band3Box0731.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0731.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0731,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0731.signs i (model_relativeHlawka330Band3Box0731.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0731 p (279/80 : ℝ) (1117/320:ℚ) (1117/797:ℚ) supportGridRelative1117d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1117d320n64,support_relativeHlawka330Band3Box0731,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0731 valid_relativeHlawka330Band3Box0731
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (279/80 : ℝ)≤p) (hb : p≤(1117/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0730 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0731 p ha hb X h he ht

#print axioms solution
