-- Prove2me | solution 1 for Hlawka320.b0r208
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:01:03.941673+00:00
-- url     : https://prove2.me/submissions/1e9c69b2-da6e-457e-9125-88d1c4e4678d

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

def gridExponentsRelative2079d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113067162331, 10113067162334), (10226524822133, 10226524822136), (10340371308651, 10340371308654),
  (10454604971000, 10454604971003), (10569224177780, 10569224177783), (10684227316701, 10684227316704), (10799612794215, 10799612794218),
  (10915379035166, 10915379035169), (11031524482439, 11031524482442), (11148047596627, 11148047596630), (11264946855697, 11264946855700),
  (11382220754676, 11382220754679), (11499867805337, 11499867805340), (11617886535894, 11617886535897), (11736275490704, 11736275490707),
  (11855033229985, 11855033229988), (11974158329527, 11974158329530), (12093649380418, 12093649380421), (12213504988781, 12213504988784),
  (12333723775507, 12333723775510), (12454304376001, 12454304376004), (12575245439934, 12575245439937), (12696545630998, 12696545631001),
  (12818203626671, 12818203626674), (12940218117980, 12940218117983), (13062587809280, 13062587809283), (13185311418028, 13185311418031),
  (13308387674570, 13308387674573), (13431815321929, 13431815321932), (13555593115594, 13555593115597), (13679719823326, 13679719823329),
  (13804194224954, 13804194224957), (13929015112182, 13929015112185), (14054181288408, 14054181288411), (14179691568528, 14179691568531),
  (14305544778765, 14305544778768), (14431739756487, 14431739756490), (14558275350036, 14558275350039), (14685150418558, 14685150418561),
  (14812363831839, 14812363831842), (14939914470141, 14939914470144), (15067801224044, 15067801224047), (15196022994292, 15196022994295),
  (15324578691640, 15324578691643), (15453467236705, 15453467236708), (15582687559818, 15582687559821), (15712238600887, 15712238600890),
  (15842119309250, 15842119309253), (15972328643544, 15972328643547), (16102865571565, 16102865571568), (16233729070142, 16233729070145),
  (16364918125002, 16364918125005), (16496431730649, 16496431730652), (16628268890238, 16628268890241), (16760428615449, 16760428615452),
  (16892909926377, 16892909926380), (17025711851405, 17025711851408), (17158833427097, 17158833427100), (17292273698081, 17292273698084),
  (17426031716943, 17426031716946), (17560106544111, 17560106544114), (17694497247759, 17694497247762), (17829202903694, 17829202903697),
  (17964222595259, 17964222595262), (18099555413231, 18099555413234), (18235200455720, 18235200455723), (18371156828077, 18371156828080),
  (18507423642797, 18507423642800), (18644000019423, 18644000019426), (18780885084458, 18780885084461), (18918077971275, 18918077971278),
  (19055577820027, 19055577820030), (19193383777559, 19193383777562), (19331494997328, 19331494997331), (19469910639313, 19469910639316),
  (19608629869938, 19608629869941), (19747651861987, 19747651861990), (19886975794530, 19886975794533), (20026600852837, 20026600852840),
  (20166526228310, 20166526228313), (20306751118401, 20306751118404), (20447274726541, 20447274726544), (20588096262068, 20588096262071),
  (20729214940152, 20729214940155), (20870629981729, 20870629981732), (21012340613427, 21012340613430), (21154346067501, 21154346067504),
  (21296645581768, 21296645581771), (21439238399536, 21439238399539), (21582123769542, 21582123769545), (21725300945888, 21725300945891),
  (21868769187981, 21868769187984), (22012527760465, 22012527760468), (22156575933168, 22156575933171), (22300912981035, 22300912981038),
  (22445538184076, 22445538184079), (22590450827302, 22590450827305), (22735650200673, 22735650200676), (22881135599041, 22881135599044),
  (23026906322090, 23026906322093), (23172961674290, 23172961674293), (23319300964838, 23319300964841), (23465923507605, 23465923507608),
  (23612828621088, 23612828621091), (23760015628356, 23760015628359), (23907483857002, 23907483857005), (24055232639091, 24055232639094),
  (24203261311112, 24203261311115), (24351569213934, 24351569213937), (24500155692751, 24500155692754), (24649020097044, 24649020097047),
  (24798161780529, 24798161780532), (24947580101114, 24947580101117), (25097274420855, 25097274420858), (25247244105912, 25247244105915),
  (25397488526504, 25397488526507), (25548007056870, 25548007056873), (25698799075222, 25698799075225), (25849863963711, 25849863963714),
  (26001201108377, 26001201108380), (26152809899116, 26152809899119), (26304689729640, 26304689729643), (26456839997432, 26456839997435),
  (26609260103716, 26609260103719), (26761949453411, 26761949453414), (26914907455100, 26914907455103), (27068133520988, 27068133520991),
  (27221627066871, 27221627066874)
]

def supportGridRelative2079d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2079d640n128[i.val]!⟩

theorem supportGridValidRelative2079d640n128 : supportGridRelative2079d640n128.Valid (2079/1439:ℚ) (2079/1439:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1039/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (594950950211/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (164664839477/1000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3094950950211/2500000000000 : ℝ) ^ (1039/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3094950950211/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(1039/320:ℚ)) ⟨3094950950211, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (7013226097807/5000000000000 : ℝ) ^ (1039/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7013226097807/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1039/320:ℚ)) ⟨7013226097807, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1039/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58993/50000:ℚ),(2268339/1000000:ℚ),(356469/500000:ℚ),(594950950211/2500000000000:ℚ),(164664839477/1000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0Box2080_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000003801/10000000000000:ℚ),(287891/100000000:ℚ),(287891/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2080_0_valid : cap_relativeHlawka320Band0Box2080_0.Valid (1039/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2080_0) (p:=(1039/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩,⟨(5844531489/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5844531489/5000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2080_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000003801/10000000000000:ℚ),(2427/4000000:ℚ),(287891/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2080_1_valid : cap_relativeHlawka320Band0Box2080_1.Valid (1039/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2080_1) (p:=(1039/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩,⟨(38478927/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/312500000000:ℚ),(5844531489/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2080_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(312411243529/312500000000:ℚ),(128777/25000000:ℚ),(287867/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2080_2_valid : cap_relativeHlawka320Band0Box2080_2.Valid (1039/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2080_2) (p:=(1039/320:ℚ)) (caps:=![⟨(38478927/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/312500000000:ℚ),(5844531489/5000000000000:ℚ)⟩,⟨(5844531489/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5844531489/5000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2080_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(312411243529/312500000000:ℚ),(128777/25000000:ℚ),(6067/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2080_3_valid : cap_relativeHlawka320Band0Box2080_3.Valid (1039/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2080_3) (p:=(1039/320:ℚ)) (caps:=![⟨(38478927/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/312500000000:ℚ),(38478927/312500000000:ℚ)⟩,⟨(5844531489/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5844531489/5000000000000:ℚ),(38478927/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2080_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498580025887/2500000000000:ℚ),(64383/12500000:ℚ),(64383/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2080_4_valid : cap_relativeHlawka320Band0Box2080_4.Valid (1039/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2080_4) (p:=(1039/320:ℚ)) (caps:=![⟨(38478927/312500000000:ℚ),(38478927/312500000000:ℚ)⟩,⟨(38478927/312500000000:ℚ),(5844531489/5000000000000:ℚ)⟩,⟨(5844531489/5000000000000:ℚ),(38478927/312500000000:ℚ)⟩,⟨(5844531489/5000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2080_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(79785213773/80000000000:ℚ),(1217877/50000000:ℚ),(287659/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2080_5_valid : cap_relativeHlawka320Band0Box2080_5.Valid (1039/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2080_5) (p:=(1039/320:ℚ)) (caps:=![⟨(5844531489/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5844531489/5000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩,⟨(11096511451/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11096511451/1000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2080_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000003801/10000000000000:ℚ),(1361823/100000000:ℚ),(287891/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2080_6_valid : cap_relativeHlawka320Band0Box2080_6.Valid (1039/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2080_6) (p:=(1039/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩,⟨(11096511451/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11096511451/1000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2080_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493287931741/2500000000000:ℚ),(170091/12500000:ℚ),(1217877/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2080_7_valid : cap_relativeHlawka320Band0Box2080_7.Valid (1039/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2080_7) (p:=(1039/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11096511451/1000000000000:ℚ)⟩,⟨(11096511451/1000000000000:ℚ),(5844531489/5000000000000:ℚ)⟩,⟨(11096511451/1000000000000:ℚ),(11096511451/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2080_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1361823/100000000:ℚ),(1361823/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2080_8_valid : cap_relativeHlawka320Band0Box2080_8.Valid (1039/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2080_8) (p:=(1039/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11096511451/1000000000000:ℚ)⟩,⟨(11096511451/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11096511451/1000000000000:ℚ),(11096511451/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box2080 : ChartReplay 128 141 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2079d640n128 (by decide) (2079/1439:ℚ) 53428289077776499795220593688139187252742952029774430100082237153698017636538114289689067823053900316117616925708602870328318387285065649494198295825424529852664221886053121715961801810383420556144246491228538521568938134152655215761541149758409914633380556178335020671755100749090091560327888650175661904654554594372404664705982901183974890946321889254208604844027341788821071208771400286092337122656566308458058143921777136431787811330689385782314381540407275624085170115384992855752462951369774630757278909509397243730209746468828745403755936360296210968538931941057470697271379615930514359612855218438168876172641767725221699889402144953932680341620504348380054099792025359291815489381969078873401144790727332729804906490214402714060005092256763444810558361943082343557375182957003195500757706928181948192479084778976017167887363144426352729122652296471913568967451421499398289251094742378250684076700230577301985751038635314723272988338979434963056836950201561994223135460134938214982391686037889182864871979865123713668043794538658553619925585526737978627832971963242384237070102190564988967811661927750514591636094022153881439141890277622896341311810416134230045465383121706123374559116951911051037971363583655861388085289492166714091019152763265607150862780761570791415778310981354166678416287774202484372204044544328987641714780874933113071308489941880413713145010251182886078466607999118584540871941546859999107662289543388268429507353191360383042567552828762323162653102849267641872618633003152712307057554760919811362411459557616527358586673188358393357050892199211278760855549801829666698746628009489911830694824817786315399530699767372203448277095346162507241481844116121906730828170449814058664035213500736761940046529001109362444766944051087483846448725594945069568401422208768563042207626107163717669472867810160203656745955292891637143620900828061358122237442562572097458658063254892243369985898003264491845781213750221627956935130225089573192986726375341629177048937609873299874122146935076445261577366658908870740249696867203932997083668849842673842564530205920221640153732503561803391451477079814744233795342415496523278005010895654749001394842967570896903576577061339934158530365851139924103371231368303406968927776291844953040450246177160893177567334993368468507397405142714646173021123255613218194662711723332987378449744691541018464536547239225573580261673691374132988147984215643898586963300267587827453249682392405565161898437383209135658062080980764151538541204778401326206657555237215835720763858273452572362745666505055910414316049451443084206419530727546342523719583477331732017471705111834958896320565975144737325418692384339731890283557654908384941502556839580502562635792836721431984378132734542665435328593645618356305969581548952760103887101482005404268581400424562359745478670317166485521644640160496016273993329511350069595010040004390286264095965129402296064725646881129876090559330937994713007503074217883320475051189174981493760103357554020404394895859239079982731427796418653080649452065244522101468145224177856131737958619556984348260404148017935672458797264647914373081980681462126458915710393521999182350950829746503648698818205845091924777858062886610693850870709952320274534133780032963430942965989877498012611226350991615036659895516798232714702716782642468318036896650159820859159422508951328806595819051227040266055593583611539060308198604018158101520883880086663670087790409833804281070404432412360594731463060293793282174585006766178253824721671166490426488357671335404301927577440142862395276230178542986435583288303808766408225560122575261876760297435155009315827077265071959410673665557122801626 j.val
  caps := ![cap_relativeHlawka320Band0Box2080_0,cap_relativeHlawka320Band0Box2080_1,cap_relativeHlawka320Band0Box2080_2,cap_relativeHlawka320Band0Box2080_3,cap_relativeHlawka320Band0Box2080_4,cap_relativeHlawka320Band0Box2080_5,cap_relativeHlawka320Band0Box2080_6,cap_relativeHlawka320Band0Box2080_7,cap_relativeHlawka320Band0Box2080_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box2080_0 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541544477934244605688827447761890603749470882230206732617469208087287790931137341361263931172062264501497810876602782290828318130272840284645287873139668840098198523906914117453005855520074021958095308684395461611134359396792893020501283263283456 (-509879333642358177/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_1 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541559507013650075111431432720714747111359445668407670012832790095569867502280469115611751629837453722390037512230265252856753789947351452020707884918847062668656864940851339931270987209833220835301041726521336893204032948701731127049654050291968 (-1019763011450182167/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_2 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541540544847606842558768591806226078269464957535179815502624011774059599285164635780018112408940307564472840792506559364289343462822060872172252424003811829321948595235164796907079926666401897597579410128814840686706563298579016501499771342921857 (-1019757556685065713/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_3 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541644185587561252834372400218404668158423169593800937109376372998455330760853181933037733129947378044368371627139987299147401761949067822755746640059611175753027259913478911504070030199570593888227729997911406161801672516049269250723169289572483 (-1019787390148566489/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_4 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541628453241008780843117145157690177246649435990139863035161343267735385568009716512931605711276260729462182233793722846426433393931943793332556271817849444669490321607788209640219759346418142984868832120660056576811827056107986433010718584144132 (-509891422158258927/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_5 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541635850569520472870427166291193470738878923675565088786583997469085403517917498034055902672933773528791987322251475933587236722717363580797870012324269786603790238586000177139612212077541202296856977779089146894914621386092101445528173639696644 (-1019784981087412713/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_6 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541533928927036746952499903641167547855633749481696048154679385579711585662937005463821864109222578038585221933960791933206481985348979913660066089709548214022836263687440326989759052898470469678619257789732833804377625746105108170818905736806656 (-40790225917807017/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_7 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541479542934318447629222332753802892339676253561255940348869229031713604706527707294250542312692815588433852019204895485035129312874426102129188842739407534142934683881919579836695430924981712051358422062602729314726149402623621422708737098711296 (-40789599222790839/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_8 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541134160624240230232939206583067541469508296211716163186510845521921202522567192485735087959314001266599002733027782023379673654011073180677611017038568408042723637424697875995807843610757811254253688445243886268733507226361901817848242000167168 (-254910135281419101/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_9 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3540477517484189878844086653063124052045662537798465871034577884856986461009080157198338954998936704266508773809517916884543322164913724785654164993109514470827643841972539137998087731098263360350857909226949153387647496835194052545575775864885376 (-1019451453617990571/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_10 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3539742368892964985660645632418981016802340227136173369906808937365532572515930788723458191948421490480926564170203053320127421509423573068651526652344611915272437570892340667824783157577725905384697546070241549937231264178953461837197915757297792 (-40769590567986603/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_11 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541308987627652384571215150995726190784613370622951558061278242156530722285841127892516266405634192093309256862158898482877358289439301055755136419846427597818190616776816935432275818867128832176898041011473170923454905017047381912034572652957824 (-509845433238925077/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_12 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541147548746968695780923936167122174503928011281671285827645990602225730332615195492201843664285055636860116357823701480642195017920100879738845669307369309301807996894200771882025945631104396182708427327515722828993992436416497464137282834956418 (-3186388790632497/781250000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_13 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3540571755281916659186758217548509705781967585927078338405034084835856023828555540802930562682054636827770941696485159332071638305491193812552761816125518724616099623152391385500337679293920696853682983609371364306979390385945882500339893379260546 (-40779143544620847/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_14 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3541521244071454908166302258498730315839688652110980821250174550310977322278933163194229426030359197607050047723844981329451671623878131606009422882940125308692430288970955480579711872754023490566486632818827499298930156638525381484295984213983496 (-1019751984133569969/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_15 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3539858981004746218646019688705474014003515493203737800564988941610583944959454457437132101865736325572075345582547444364192401323432588887753316024819518979648453238703306617297342385903714578131404343059252575878763770381537195762216940451201280 (-509636667157901151/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_16 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3539581945842604903654072121471350175678770255261734204113085576640559372148639899735889582881546996966437355190608263565010632545634535818803175098502734799568961892570472006773022712368026179477385927959957128976422270467249379101826335688687877 (-10191935808938103/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_17 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3532279245832826886842342326644112626107295107836040110890281762836726402010037199709091108716902103043132348921737553896806858571101636876182796863630539536734994993409235559186242353875508074149875532111234640108860110539922329506384297394856066 (-508545406279566897/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2080_18 : ReplayLeaf 141 9 := (decodeReplayLeaf 16 3537337195249480379990397275615088763054666778036612769019047853152377603931447726017726611556380217282428903747140619934475565450849091503678690245089537787585842678883098939087073846000448241469049279751541857497567107035067421601860068694007938 (-203709445022402433/50000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box2080 : ChartTree 141 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 2 false
                (.leaf leaf_relativeHlawka320Band0Box2080_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band0Box2080_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band0Box2080_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0Box2080_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0Box2080_4)
                        (.leaf leaf_relativeHlawka320Band0Box2080_5))))))
              (.leaf leaf_relativeHlawka320Band0Box2080_6))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0Box2080_7)
              (.leaf leaf_relativeHlawka320Band0Box2080_8)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0Box2080_9)
              (.leaf leaf_relativeHlawka320Band0Box2080_10))
            (.leaf leaf_relativeHlawka320Band0Box2080_11)))
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0Box2080_12)
          (.leaf leaf_relativeHlawka320Band0Box2080_13)))
      (.leaf leaf_relativeHlawka320Band0Box2080_14))
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0Box2080_15)
          (.leaf leaf_relativeHlawka320Band0Box2080_16))
        (.leaf leaf_relativeHlawka320Band0Box2080_17))
      (.leaf leaf_relativeHlawka320Band0Box2080_18))

private def supportIndex_relativeHlawka320Band0Box2080 {n : ℕ} (start : ℕ) (h : start+n≤141)
    (j : Fin n) : Fin 141 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0Box2080_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box2080.support (supportIndex_relativeHlawka320Band0Box2080 0 (by decide) j)).witness).Valid supportGridRelative2079d640n128 (2079/1439:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box2080_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box2080.support (supportIndex_relativeHlawka320Band0Box2080 64 (by decide) j)).witness).Valid supportGridRelative2079d640n128 (2079/1439:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box2080_through141 : ∀ j : Fin 13, ((model_relativeHlawka320Band0Box2080.support (supportIndex_relativeHlawka320Band0Box2080 128 (by decide) j)).witness).Valid supportGridRelative2079d640n128 (2079/1439:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box2080 : ∀ j, ((model_relativeHlawka320Band0Box2080.support j).witness).Valid supportGridRelative2079d640n128 (2079/1439:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box2080 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box2080_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box2080 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box2080_through128 a
    rwa [hEq] at hValid
  by_cases ht141 : j.val<141
  · let a : Fin 13 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box2080 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box2080_through141 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0Box2080_0_valid : leaf_relativeHlawka320Band0Box2080_0.Valid model_relativeHlawka320Band0Box2080 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false false) leaf_relativeHlawka320Band0Box2080_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_1_valid : leaf_relativeHlawka320Band0Box2080_1.Valid model_relativeHlawka320Band0Box2080 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0Box2080_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_2_valid : leaf_relativeHlawka320Band0Box2080_2.Valid model_relativeHlawka320Band0Box2080 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0Box2080_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_3_valid : leaf_relativeHlawka320Band0Box2080_3.Valid model_relativeHlawka320Band0Box2080 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320Band0Box2080_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_4_valid : leaf_relativeHlawka320Band0Box2080_4.Valid model_relativeHlawka320Band0Box2080 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0Box2080_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_5_valid : leaf_relativeHlawka320Band0Box2080_5.Valid model_relativeHlawka320Band0Box2080 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band0Box2080_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_6_valid : leaf_relativeHlawka320Band0Box2080_6.Valid model_relativeHlawka320Band0Box2080 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0Box2080_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_7_valid : leaf_relativeHlawka320Band0Box2080_7.Valid model_relativeHlawka320Band0Box2080 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0Box2080_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_8_valid : leaf_relativeHlawka320Band0Box2080_8.Valid model_relativeHlawka320Band0Box2080 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0Box2080_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_9_valid : leaf_relativeHlawka320Band0Box2080_9.Valid model_relativeHlawka320Band0Box2080 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0Box2080_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_10_valid : leaf_relativeHlawka320Band0Box2080_10.Valid model_relativeHlawka320Band0Box2080 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0Box2080_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_11_valid : leaf_relativeHlawka320Band0Box2080_11.Valid model_relativeHlawka320Band0Box2080 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band0Box2080_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_12_valid : leaf_relativeHlawka320Band0Box2080_12.Valid model_relativeHlawka320Band0Box2080 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band0Box2080_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_13_valid : leaf_relativeHlawka320Band0Box2080_13.Valid model_relativeHlawka320Band0Box2080 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band0Box2080_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_14_valid : leaf_relativeHlawka320Band0Box2080_14.Valid model_relativeHlawka320Band0Box2080 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0Box2080_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_15_valid : leaf_relativeHlawka320Band0Box2080_15.Valid model_relativeHlawka320Band0Box2080 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0Box2080_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_16_valid : leaf_relativeHlawka320Band0Box2080_16.Valid model_relativeHlawka320Band0Box2080 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0Box2080_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_17_valid : leaf_relativeHlawka320Band0Box2080_17.Valid model_relativeHlawka320Band0Box2080 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0Box2080_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2080_18_valid : leaf_relativeHlawka320Band0Box2080_18.Valid model_relativeHlawka320Band0Box2080 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2080) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0Box2080_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box2080 : tree_relativeHlawka320Band0Box2080.Valid model_relativeHlawka320Band0Box2080 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0Box2080_0_valid,⟨leaf_relativeHlawka320Band0Box2080_1_valid,⟨leaf_relativeHlawka320Band0Box2080_2_valid,⟨leaf_relativeHlawka320Band0Box2080_3_valid,⟨leaf_relativeHlawka320Band0Box2080_4_valid,leaf_relativeHlawka320Band0Box2080_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0Box2080_6_valid⟩,⟨leaf_relativeHlawka320Band0Box2080_7_valid,leaf_relativeHlawka320Band0Box2080_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0Box2080_9_valid,leaf_relativeHlawka320Band0Box2080_10_valid⟩,leaf_relativeHlawka320Band0Box2080_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0Box2080_12_valid,leaf_relativeHlawka320Band0Box2080_13_valid⟩⟩,leaf_relativeHlawka320Band0Box2080_14_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0Box2080_15_valid,leaf_relativeHlawka320Band0Box2080_16_valid⟩,leaf_relativeHlawka320Band0Box2080_17_valid⟩,leaf_relativeHlawka320Band0Box2080_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box2080 (p : ℝ) (hpa : (1039/320 : ℝ)≤p) (hpb : p≤(2079/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58993/50000 : ℝ) (2268339/1000000 : ℝ) (356469/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box2080.orders model_relativeHlawka320Band0Box2080.signs := by
    simpa only [model_relativeHlawka320Band0Box2080,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box2080.orders model_relativeHlawka320Band0Box2080.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box2080.orders model_relativeHlawka320Band0Box2080.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box2080.caps j).Valid (1039/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box2080_0_valid
    · exact cap_relativeHlawka320Band0Box2080_1_valid
    · exact cap_relativeHlawka320Band0Box2080_2_valid
    · exact cap_relativeHlawka320Band0Box2080_3_valid
    · exact cap_relativeHlawka320Band0Box2080_4_valid
    · exact cap_relativeHlawka320Band0Box2080_5_valid
    · exact cap_relativeHlawka320Band0Box2080_6_valid
    · exact cap_relativeHlawka320Band0Box2080_7_valid
    · exact cap_relativeHlawka320Band0Box2080_8_valid
  have hExtra : model_relativeHlawka320Band0Box2080.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box2080.extra.bound := by
    simp only [model_relativeHlawka320Band0Box2080,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box2080.signs i (model_relativeHlawka320Band0Box2080.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box2080 p (1039/320 : ℝ) (2079/640:ℚ) (2079/1439:ℚ) supportGridRelative2079d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2079d640n128,support_relativeHlawka320Band0Box2080,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box2080 valid_relativeHlawka320Band0Box2080
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1039/320 : ℝ)≤p) (hb : p≤(2079/640 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (58993/50000 : ℝ) (2268339/1000000 : ℝ) (356469/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0Box2080 p ha hb X h he ht

#print axioms solution
