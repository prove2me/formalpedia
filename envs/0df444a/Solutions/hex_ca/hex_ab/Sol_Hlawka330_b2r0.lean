-- Prove2me | solution 1 for Hlawka330.b2r0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:25:26.793112+00:00
-- url     : https://prove2.me/submissions/aefd3fbe-6ca3-4557-9f2d-a75228d3520c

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

def gridExponentsRelative109d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221901025805, 10221901025808), (10445225389193, 10445225389196), (10669960446077, 10669960446080),
  (10896093852346, 10896093852349), (11123613552424, 11123613552427), (11352507768427, 11352507768430), (11582764989883, 11582764989886),
  (11814373963962, 11814373963965), (12047323686208, 12047323686211), (12281603391710, 12281603391713), (12517202546718, 12517202546721),
  (12754110840654, 12754110840657), (12992318178498, 12992318178501), (13231814673533, 13231814673536), (13472590640428, 13472590640431),
  (13714636588625, 13714636588628), (13957943216037, 13957943216040), (14202501403013, 14202501403016), (14448302206575, 14448302206578),
  (14695336854902, 14695336854905), (14943596742050, 14943596742053), (15193073422899, 15193073422902), (15443758608301, 15443758608304),
  (15695644160442, 15695644160445), (15948722088384, 15948722088387), (16202984543788, 16202984543791), (16458423816812, 16458423816815),
  (16715032332166, 16715032332169), (16972802645324, 16972802645327), (17231727438885, 17231727438888), (17491799519064, 17491799519067),
  (17753011812326, 17753011812329), (18015357362138, 18015357362141), (18278829325850, 18278829325853), (18543420971677, 18543420971680),
  (18809125675808, 18809125675811), (19075936919602, 19075936919605), (19343848286894, 19343848286897), (19612853461394, 19612853461397),
  (19882946224174, 19882946224177), (20154120451243, 20154120451246), (20426370111210, 20426370111213), (20699689263015, 20699689263018),
  (20974072053749, 20974072053752), (21249512716534, 21249512716537), (21526005568487, 21526005568490), (21803545008735, 21803545008738),
  (22082125516507, 22082125516510), (22361741649281, 22361741649284), (22642388040988, 22642388040991), (22924059400280, 22924059400283),
  (23206750508845, 23206750508848), (23490456219777, 23490456219780), (23775171455997, 23775171456000), (24060891208719, 24060891208722),
  (24347610535965, 24347610535968), (24635324561126, 24635324561129), (24924028471558, 24924028471561), (25213717517230, 25213717517233),
  (25504387009403, 25504387009406), (25796032319352, 25796032319355), (26088648877121, 26088648877124), (26382232170317, 26382232170320),
  (26676777742938, 26676777742941)
]

def supportGridRelative109d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative109d32n64[i.val]!⟩

theorem supportGridValidRelative109d32n64 : supportGridRelative109d32n64.Valid (109/77:ℚ) (109/77:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0000_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0000_0_valid : cap_relativeHlawka330Band2Box0000_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0000_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0000_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(39971/20000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0000_1_valid : cap_relativeHlawka330Band2Box0000_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0000_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0000_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0000_2_valid : cap_relativeHlawka330Band2Box0000_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0000_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0000_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0000_3_valid : cap_relativeHlawka330Band2Box0000_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0000_3) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0000_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0000_4_valid : cap_relativeHlawka330Band2Box0000_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0000_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0000_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0000_5_valid : cap_relativeHlawka330Band2Box0000_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0000_5) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0000_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0000_6_valid : cap_relativeHlawka330Band2Box0000_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0000_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0000_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0000_7_valid : cap_relativeHlawka330Band2Box0000_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0000_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0000 : ChartReplay 64 46 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative109d32n64 (by decide) (109/77:ℚ) 411569682682207290864910808661166238076906564136935484885351529136530057690599635084952271191975029955759709235090041697413001698711585482908700831318884858181159323934723179468885556495274096873795290947279425985548500838766522873271781201573230614271512367257648610517533029006344739707613254344035151728020491847458761702700801906158777711785386948502737956850167161921082474271059437446237709469401079451358465448374295010224055803069618359183994374470274772119682577220351448210480870450754766960575048335958112035337296375587266653127279295402376893592244285606900245462487945702735540866062322251746355904105139840962165388791107329284950597450816845577454696515183371411211388901996163651318742537092580394509037930405799966655228743214746922419598668324470096371342173024550732645052426692995949567365037760814843477898073884375272866947589697845374607810455354074882588822851067391504191775154582885136984391754114967561398675732577597335428621424656131998965030763506103708930005617032667569436965646250102138376126048091037594725831754443733116392939330606726996680014246011904334531015555742787835879503436950130247202087243029993952651147448858906344280415429575455366566985486 j.val
  caps := ![cap_relativeHlawka330Band2Box0000_0,cap_relativeHlawka330Band2Box0000_1,cap_relativeHlawka330Band2Box0000_2,cap_relativeHlawka330Band2Box0000_3,cap_relativeHlawka330Band2Box0000_4,cap_relativeHlawka330Band2Box0000_5,cap_relativeHlawka330Band2Box0000_6,cap_relativeHlawka330Band2Box0000_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0000_0 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 3833081112838656121661532711475854025825821459466429262247299120351555011553129839234963805994221032480101323732308095881114919030669196567959062643028712988549126848479381978392583056900449116237262089140464916878880026051639894621232719652651264 (-110370426284474553/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0000_1 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 3827590810408053084225775275961969914638158721068346581485707333511536037691748486697837602838672577011025042150646434477785761618033470338542372105671058116366570330702295392391779161707406597946044968628543971841854183694701779247454700040552704 (-220424674229615181/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0000_2 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 3829084002843184692372412442365785126890509680283290648707015691433865100475352857468864213265707640422566548694599784998027713087450753385499380666385885623773984732607481890781846718753506173247039501987196460039185938361455659891703375799451904 (-220510663018870437/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0000_3 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 3833217312242834089636731743260311219536199149689162365648034161968731860946273219413544484606128224300556190889605370622713427702649235527787447952336605441464161713065942610779929070088401515952665028859050765832232564317145824203497221197353088 (-220748696479345719/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0000_4 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 3831752979807669687644877716144789919278189177185093170911602501012820512462279987209372719125554371652702557205656045074527783454422497306990891287715309070200091560882157788474305726397944400027657538706619987269198848035742859682113936644571396 (-220664365335792543/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0000_5 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 3832762715149486072691897460764861785257479389977626257467613879009249498598538985370612611484162205850362763320221123393144619177582789875786644793474917106456371995132698524908481562443825489358569317154162238812907063526333987662409190818119940 (-27590314112386071/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0000_6 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 3832761282568260628464606769689905521037649798520927679245999841965816575033716108034492227242951574915627494754279311560445694647670193423339936123316379391238961547027400815944841699921096001772446742055041071850070028082688863027690837202980994 (-107774624341377/24414062500000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0000_7 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 3828818350190055657426788099285633179138483086405716850114561337403242714736657954318025394664076674438062432772839513848017003851286566065648499207882634661792502182518271357617514834147914188075837022523577044241718364347895816238738337188003970 (-1102476851585949/250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0000_8 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 3827916084487106858167591696339077202661225802920858014850907629555749945317015846583992964745400904171283693505898624850262427714560573580340328293414643370654315700651868740774538920164866197025674619059135522213750628742923368311913301127303298 (-22044340664312511/5000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0000 : ChartTree 46 8 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band2Box0000_0)
              (.leaf leaf_relativeHlawka330Band2Box0000_1))
            (.leaf leaf_relativeHlawka330Band2Box0000_2))
          (.leaf leaf_relativeHlawka330Band2Box0000_3))
        (.leaf leaf_relativeHlawka330Band2Box0000_4))
      (.leaf leaf_relativeHlawka330Band2Box0000_5))
    (.split 2 false
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band2Box0000_6)
        (.leaf leaf_relativeHlawka330Band2Box0000_7))
      (.leaf leaf_relativeHlawka330Band2Box0000_8))

private theorem support_relativeHlawka330Band2Box0000 : ∀ j, ((model_relativeHlawka330Band2Box0000.support j).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0000_0_valid : leaf_relativeHlawka330Band2Box0000_0.Valid model_relativeHlawka330Band2Box0000 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0000_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0000_1_valid : leaf_relativeHlawka330Band2Box0000_1.Valid model_relativeHlawka330Band2Box0000 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0000_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0000_2_valid : leaf_relativeHlawka330Band2Box0000_2.Valid model_relativeHlawka330Band2Box0000 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0000_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0000_3_valid : leaf_relativeHlawka330Band2Box0000_3.Valid model_relativeHlawka330Band2Box0000 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0000_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0000_4_valid : leaf_relativeHlawka330Band2Box0000_4.Valid model_relativeHlawka330Band2Box0000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0000_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0000_5_valid : leaf_relativeHlawka330Band2Box0000_5.Valid model_relativeHlawka330Band2Box0000 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0000_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0000_6_valid : leaf_relativeHlawka330Band2Box0000_6.Valid model_relativeHlawka330Band2Box0000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0000_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0000_7_valid : leaf_relativeHlawka330Band2Box0000_7.Valid model_relativeHlawka330Band2Box0000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0000_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0000_8_valid : leaf_relativeHlawka330Band2Box0000_8.Valid model_relativeHlawka330Band2Box0000 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0000_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0000 : tree_relativeHlawka330Band2Box0000.Valid model_relativeHlawka330Band2Box0000 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0000_0_valid,leaf_relativeHlawka330Band2Box0000_1_valid⟩,leaf_relativeHlawka330Band2Box0000_2_valid⟩,leaf_relativeHlawka330Band2Box0000_3_valid⟩,leaf_relativeHlawka330Band2Box0000_4_valid⟩,leaf_relativeHlawka330Band2Box0000_5_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0000_6_valid,leaf_relativeHlawka330Band2Box0000_7_valid⟩,leaf_relativeHlawka330Band2Box0000_8_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0000 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(109/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0000.orders model_relativeHlawka330Band2Box0000.signs := by
    simpa only [model_relativeHlawka330Band2Box0000,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0000.orders model_relativeHlawka330Band2Box0000.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0000.orders model_relativeHlawka330Band2Box0000.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0000.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0000_0_valid
    · exact cap_relativeHlawka330Band2Box0000_1_valid
    · exact cap_relativeHlawka330Band2Box0000_2_valid
    · exact cap_relativeHlawka330Band2Box0000_3_valid
    · exact cap_relativeHlawka330Band2Box0000_4_valid
    · exact cap_relativeHlawka330Band2Box0000_5_valid
    · exact cap_relativeHlawka330Band2Box0000_6_valid
    · exact cap_relativeHlawka330Band2Box0000_7_valid
  have hExtra : model_relativeHlawka330Band2Box0000.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0000.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0000,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0000.signs i (model_relativeHlawka330Band2Box0000.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0000 p (17/5 : ℝ) (109/32:ℚ) (109/77:ℚ) supportGridRelative109d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative109d32n64,support_relativeHlawka330Band2Box0000,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0000 valid_relativeHlawka330Band2Box0000
private def cap_relativeHlawka330Band2Box0001_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9957402570101/10000000000000:ℚ),(475953/25000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0001_6_valid : cap_relativeHlawka330Band2Box0001_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0001_6) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0001 : ChartReplay 64 123 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative109d32n64 (by decide) (109/77:ℚ) 5551417358357273331908028861053210860426160630649777093660459957486860317605360883171737167299790612985558645350311617428627325852350656517717650381525402810884084545294157365491662227537038740570900022826673394951127628146271281340156213283996116760240079824514339497747883729431299755708052801630334389381951116430514597283757026727127528957226204072201328999137471297670409597398973815593589304617699527400940851033560183154096270012357928181194362497862971312812655243991131971401509663062844792816073043161872007624617746532362881658643496557010668532397175304266044398299383270213847386596034199295974706354339836802260985711287361853649260778419676826744590751124359115397129784052766142585227314926399369859067382272717702618997106738113511557381360858678496302404447805507531856709621254523203455679678515961276581747560965442520118470329637759568793503126599689654846497179125797538231417399940481647808895976349715775272602617543475842201842576562207770993513965965548094596821241153150151248778761608591380347761114510705098120134209437202089399064376384424612241004509471218346892182430341481747380423736344855278330116364378734840108459617630135796286539968149303269838435541854288698833250953930269053375682167565235440523594031536681344574437098124359235445283303086846736590299186922191278071925099501279493428202556611676327668105537802460170838358179758058907164292091752639092506865257936309412705107290778336696006638817773312142017892443822742912556013262254491778485421188450925186696246639141617138348523622501081628033900179834198731089730625034721603510959401123133181769706619485926705960878855596164071950583965810560883349097572519311161748988529121700630374866520379515466070574520021318867667769651469946380100776979278692436005904706537317854626945052947206575435795159622578050187298336214410056876316289347070473309794254076215106246226570936230122279743385773259796869308030120541728202197552149628074918329840722615697432984044563313433396899340785904429695998157228387477254930356061938994597155488089040134857033440545936731077146941903061055025485717417649033536254724755279920328856013398092687924685323793595788438151973344420766635751733668242263307423678832491611871825607403391030761727959575038953901239353484953706014789214528396378737736646310192689371663551033044124771082310271998120440969605197973851350235071081075261959160950520264729921847806369940071429840030815797231565725398310077294531989348184812743928673474190551801923976317228781170583271607546907971875766142458483933785723332904043089008139854342336762697775011807284507072298422607166689563820032413825329705062184828640596278106804473786481260011538024610509286045851697071721806102516840374611303121912207272203196164730703453883888518686105186980131476849776578661557891620948615727745259960314461775381254385486689355179934141549005070579232809404994664038972356017783738149003708469232536876767273795998628042303035898482976495628806494352131332720529186015232328215262418281695064797334127679549529504963928185292576852986719433930325620265128807409454546003041984888908945766185066080701943427967509724485715437314937673012577666376291249204619643484719158787512 j.val
  caps := ![cap_relativeHlawka330Band2Box0000_2,cap_relativeHlawka330Band2Box0000_0,cap_relativeHlawka330Band2Box0000_3,cap_relativeHlawka330Band2Box0000_4,cap_relativeHlawka330Band2Box0000_7,cap_relativeHlawka330Band2Box0000_6,cap_relativeHlawka330Band2Box0001_6,cap_relativeHlawka330Band2Box0000_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0001_0 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3832363832442357019330943824293639776355731580206943258034098626098617538501540467747476543355885114962011558836977664231368061956326437499594864885858352264508749166290988332585392014961352725194626850887021681644842572373135522781854297204314241 (-44139908568190311/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_1 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3832351043399050705000391120730056318087756557192570311474063872602424724122642257327949970505999871428247544316485843745705856580258584972238722463611646656060005394363141843212767660655766060449420271011214371803521929123323059462480390799831169 (-22069880843585151/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_2 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3832501881178662463610826251703181411624431395455775632655567990079001210930499801959678994565019826392623444658886719218629506900916994704258831498147804124705492138588728299817022388690367217384007106401519072709075654231206571294649036481949825 (-220707490373766291/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_3 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3832597030618988258617616294162324744882915753584708064359124770770573257396973945111359706516430946994348338583755701163185817802324951078581479929803391639353471664458317439373411785207231095227224228020238831691162852167967634796658606312267905 (-11035648719964683/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_4 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3820444339892681950341078242880506882689845163405876398936670046614883086572076168593553680730750436849635835365122708442385963899073796003004894490357945898923224941205711447643490954852900496616402357138265763052626524575293752810852895345160321 (-110006558518352391/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_5 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3832926368019337347332162154140657122129945489459389928281777892685544964285047048656159611356308048420501978772050655947040522774411640862001420883688279795684865695335218597512131357984173433533266684307175244882523873782969009068158046829723777 (-27591492924967941/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_6 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3833558188433783557115791761273558856858510716494159182079144444942687763923362920155994385903904260961305141690542509962926954591974259061688251007761188966508212606743442198073528921404703111140353346718349541975581589272672650197229572724293890 (-220768321749955557/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_7 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3832440905312306027268849809405245585389030729481312852602206555926163230824388452023409785217859933017492029414664814020133893911525304198883667804941790069655596008774367456197690268860148955724272526644031669290506931345626994736702096628187394 (-220703987294554821/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_8 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3832152565781946614048802730175632972869243780072617673851930470170842874423255090746538379060916020923529554887074320558248566821414727275343257661821382504750991901609807851056231124949465342402177632850512753852971973026199641028131377779245314 (-220687380065248197/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_9 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3833281335600162280114701425669570669597991203888826720676764660188101815003899420979353211344979671371710760477131434433817261330733926117268637782913544983500127138366379958000057114270990187597912386017831352503847990193720202712062270330126466 (-220752384141651849/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_10 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3831955468652206302448291774381315761310087440358363972726775854330440985730679366758244126241372810338377688788069274263869141276866927736247184772952838368848916193310672083365442756968588576381252347339387991424456425076081040988782457245515906 (-110338013660663079/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_11 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3831975290366984967509570556210078703262663028682561096894171234435985303614607650979922810740994971782548492014416617941671447395659043130926443077631619297099194723923546872477341112813855295450155420985395587965009402142863201639006248254243078 (-220677167514393981/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_12 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3832225445095943222559085429661139016243998557496816841608607442236714393565922756533909601625033281242480863369510734210668719044040766611535606948493761366966511379738331708918410834965566503154876891039236452258999748747387875003319952873029895 (-110345789508821793/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_13 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3833586683776711746986194517147354767242192346538847935376534105575687118507520222819110760014255311095094186349046919866555796216733616359654120146209062500668549490225209090110885215071032406968347919698599080090732314641082411730758651237302535 (-220769966237528241/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0001_14 : ReplayLeaf 123 8 := (decodeReplayLeaf 16 3830405025061904116674656194212245548718285202106184684509753859324204977046782033255225614709958429739359876990905818893615880833700633837502269458986000421161265135210589941246642777814569325801203960455805255490464008183137083390439212329664775 (-22058674100090259/5000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0001 : ChartTree 123 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0001_0)
            (.leaf leaf_relativeHlawka330Band2Box0001_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0001_2)
            (.leaf leaf_relativeHlawka330Band2Box0001_3)))
        (.leaf leaf_relativeHlawka330Band2Box0001_4))
      (.leaf leaf_relativeHlawka330Band2Box0001_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0001_6)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0001_7)
              (.leaf leaf_relativeHlawka330Band2Box0001_8)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0001_9)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0001_10)
              (.leaf leaf_relativeHlawka330Band2Box0001_11))))
        (.leaf leaf_relativeHlawka330Band2Box0001_12))
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band2Box0001_13)
        (.leaf leaf_relativeHlawka330Band2Box0001_14)))

private def supportIndex_relativeHlawka330Band2Box0001 {n : ℕ} (start : ℕ) (h : start+n≤123)
    (j : Fin n) : Fin 123 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0001_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0001.support (supportIndex_relativeHlawka330Band2Box0001 0 (by decide) j)).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0001_through123 : ∀ j : Fin 59, ((model_relativeHlawka330Band2Box0001.support (supportIndex_relativeHlawka330Band2Box0001 64 (by decide) j)).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0001 : ∀ j, ((model_relativeHlawka330Band2Box0001.support j).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0001 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0001_through64 a
    rwa [hEq] at hValid
  by_cases ht123 : j.val<123
  · let a : Fin 59 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0001 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0001_through123 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0001_0_valid : leaf_relativeHlawka330Band2Box0001_0.Valid model_relativeHlawka330Band2Box0001 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0001_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_1_valid : leaf_relativeHlawka330Band2Box0001_1.Valid model_relativeHlawka330Band2Box0001 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0001_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_2_valid : leaf_relativeHlawka330Band2Box0001_2.Valid model_relativeHlawka330Band2Box0001 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0001_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_3_valid : leaf_relativeHlawka330Band2Box0001_3.Valid model_relativeHlawka330Band2Box0001 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0001_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_4_valid : leaf_relativeHlawka330Band2Box0001_4.Valid model_relativeHlawka330Band2Box0001 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0001_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_5_valid : leaf_relativeHlawka330Band2Box0001_5.Valid model_relativeHlawka330Band2Box0001 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0001_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_6_valid : leaf_relativeHlawka330Band2Box0001_6.Valid model_relativeHlawka330Band2Box0001 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0001_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_7_valid : leaf_relativeHlawka330Band2Box0001_7.Valid model_relativeHlawka330Band2Box0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0001_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_8_valid : leaf_relativeHlawka330Band2Box0001_8.Valid model_relativeHlawka330Band2Box0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0001_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_9_valid : leaf_relativeHlawka330Band2Box0001_9.Valid model_relativeHlawka330Band2Box0001 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0001_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_10_valid : leaf_relativeHlawka330Band2Box0001_10.Valid model_relativeHlawka330Band2Box0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0001_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_11_valid : leaf_relativeHlawka330Band2Box0001_11.Valid model_relativeHlawka330Band2Box0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0001_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_12_valid : leaf_relativeHlawka330Band2Box0001_12.Valid model_relativeHlawka330Band2Box0001 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0001_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_13_valid : leaf_relativeHlawka330Band2Box0001_13.Valid model_relativeHlawka330Band2Box0001 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0001_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0001_14_valid : leaf_relativeHlawka330Band2Box0001_14.Valid model_relativeHlawka330Band2Box0001 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0001) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0001_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0001 : tree_relativeHlawka330Band2Box0001.Valid model_relativeHlawka330Band2Box0001 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0001_0_valid,leaf_relativeHlawka330Band2Box0001_1_valid⟩,⟨leaf_relativeHlawka330Band2Box0001_2_valid,leaf_relativeHlawka330Band2Box0001_3_valid⟩⟩,leaf_relativeHlawka330Band2Box0001_4_valid⟩,leaf_relativeHlawka330Band2Box0001_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0001_6_valid,⟨leaf_relativeHlawka330Band2Box0001_7_valid,leaf_relativeHlawka330Band2Box0001_8_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0001_9_valid,⟨leaf_relativeHlawka330Band2Box0001_10_valid,leaf_relativeHlawka330Band2Box0001_11_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0001_12_valid⟩,⟨leaf_relativeHlawka330Band2Box0001_13_valid,leaf_relativeHlawka330Band2Box0001_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0001 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(109/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0001.orders model_relativeHlawka330Band2Box0001.signs := by
    simpa only [model_relativeHlawka330Band2Box0001,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0001.orders model_relativeHlawka330Band2Box0001.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0001.orders model_relativeHlawka330Band2Box0001.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0001.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0000_2_valid
    · exact cap_relativeHlawka330Band2Box0000_0_valid
    · exact cap_relativeHlawka330Band2Box0000_3_valid
    · exact cap_relativeHlawka330Band2Box0000_4_valid
    · exact cap_relativeHlawka330Band2Box0000_7_valid
    · exact cap_relativeHlawka330Band2Box0000_6_valid
    · exact cap_relativeHlawka330Band2Box0001_6_valid
    · exact cap_relativeHlawka330Band2Box0000_5_valid
  have hExtra : model_relativeHlawka330Band2Box0001.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0001.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0001,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0001.signs i (model_relativeHlawka330Band2Box0001.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0001 p (17/5 : ℝ) (109/32:ℚ) (109/77:ℚ) supportGridRelative109d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative109d32n64,support_relativeHlawka330Band2Box0001,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0001 valid_relativeHlawka330Band2Box0001
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(109/32 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0000 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0001 p ha hb X h he ht

#print axioms solution
