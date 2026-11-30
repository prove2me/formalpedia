-- Prove2me | solution 1 for Hlawka320.b0r56p13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:13:21.454209+00:00
-- url     : https://prove2.me/submissions/af90a807-3583-40f0-8198-79b9f79f7f19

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

def gridExponentsRelative129d40n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227267658717, 10227267658720), (10456112238340, 10456112238343), (10686520538523, 10686520538526),
  (10918479665483, 10918479665486), (11151977020449, 11151977020452), (11387000288730, 11387000288733), (11623537429321, 11623537429324),
  (11861576665044, 11861576665047), (12101106473168, 12101106473171), (12342115576493, 12342115576496), (12584592934857, 12584592934860),
  (12828527737053, 12828527737056), (13073909393121, 13073909393124), (13320727526993, 13320727526996), (13568971969483, 13568971969486),
  (13818632751585, 13818632751588), (14069700098074, 14069700098077), (14322164421383, 14322164421386), (14576016315754, 14576016315757),
  (14831246551631, 14831246551634), (15087846070298, 15087846070301), (15345805978736, 15345805978739), (15605117544699, 15605117544702),
  (15865772191983, 15865772191986), (16127761495897, 16127761495900), (16391077178904, 16391077178907), (16655711106445, 16655711106448),
  (16921655282918, 16921655282921), (17188901847814, 17188901847817), (17457443072011, 17457443072014), (17727271354189, 17727271354192),
  (17998379217400, 17998379217403), (18270759305749, 18270759305752), (18544404381207, 18544404381210), (18819307320536, 18819307320539),
  (19095461112321, 19095461112324), (19372858854117, 19372858854120), (19651493749685, 19651493749688), (19931359106336, 19931359106339),
  (20212448332355, 20212448332358), (20494754934524, 20494754934527), (20778272515721, 20778272515724), (21062994772605, 21062994772608),
  (21348915493376, 21348915493379), (21636028555603, 21636028555606), (21924327924136, 21924327924139), (22213807649073, 22213807649076),
  (22504461863799, 22504461863802), (22796284783084, 22796284783087), (23089270701245, 23089270701248), (23383413990359, 23383413990362),
  (23678709098538, 23678709098541), (23975150548250, 23975150548253), (24272732934702, 24272732934705), (24571450924255, 24571450924258),
  (24871299252905, 24871299252908), (25172272724793, 25172272724796), (25474366210772, 25474366210775), (25777574647005, 25777574647008),
  (26081893033608, 26081893033611), (26387316433338, 26387316433341), (26693839970305, 26693839970308), (27001458828732, 27001458828735),
  (27310168251745, 27310168251748)
]

def supportGridRelative129d40n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative129d40n64[i.val]!⟩

theorem supportGridValidRelative129d40n64 : supportGridRelative129d40n64.Valid (129/89:ℚ) (129/89:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560130_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560130_0_valid : cap_relativeHlawka320Band0BoxCap560130_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560130_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560130_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560130_1_valid : cap_relativeHlawka320Band0BoxCap560130_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560130_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560130_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560130_2_valid : cap_relativeHlawka320Band0BoxCap560130_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560130_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560130_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560130_3_valid : cap_relativeHlawka320Band0BoxCap560130_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560130_3) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560130_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(621402749413/625000000000:ℚ),(2624101/100000000:ℚ),(2624101/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560130_4_valid : cap_relativeHlawka320Band0BoxCap560130_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560130_4) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560130_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(147291/10000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560130_5_valid : cap_relativeHlawka320Band0BoxCap560130_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560130_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560130_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(147291/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560130_6_valid : cap_relativeHlawka320Band0BoxCap560130_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560130_6) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560130_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(160859/50000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560130_7_valid : cap_relativeHlawka320Band0BoxCap560130_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560130_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560130_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560130_8_valid : cap_relativeHlawka320Band0BoxCap560130_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560130_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560130 : ChartReplay 64 70 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative129d40n64 (by decide) (129/89:ℚ) 419498635993240725980412043977947209746621768244155415621457870415570236975940532281074084684610235395798198946900519978469842032457675408011689775422211425989033769450755872129692602753399823263666696979852955061327482184564981267098994703010401038763198215771727610578308087226385563884961111886063359674624696053489752205120359500435710228213599663394446224588703402816640952016713106217746885646729560440629681141123804364957206948760494875867416092977752679481616505912612850268624446738169383300824587171039215507862702213243925857492826246716242033491262119977036844798844925968880884709731329078622268264682048332065864391943155427381936443596313961391237381693918482883502305805986619713323408563994016630848714523749779098497879673655093679958485623362142758447805863972687940813039800055482112947854138389794010114193424790229808942306613092733419915404443068409264915926790896673775429924767387975968012940296268392600603935029473809462339798880407071576093200003088098855059486870971560205731212169731462624965301593074187709885147145303687557969655646446810938663307528950010481491960123222956479512678906528022178235444596503075278118397778079166709904418768489226049240035530193513685720165859715470754826624045076492949210021176443382922725001651425590018107973879862762975585465996790905595126793391460581735435148714369999582825952954949860891736086567359108860188175620149341753381376853097196541156039082623919133036261090532004216413108766125190464449165471010881689022726229857921823898196674440156996374738361487555633880584225180756480108628237286012561048897274406264425244505323973836567027998148715867487502639324282464537433092589884679153126218266372278339740831538885869786907049169749335904754320394964476269070032238567336501231344966131992545139771088524327572336061755965000371 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560130_0,cap_relativeHlawka320Band0BoxCap560130_1,cap_relativeHlawka320Band0BoxCap560130_2,cap_relativeHlawka320Band0BoxCap560130_3,cap_relativeHlawka320Band0BoxCap560130_4,cap_relativeHlawka320Band0BoxCap560130_5,cap_relativeHlawka320Band0BoxCap560130_6,cap_relativeHlawka320Band0BoxCap560130_7,cap_relativeHlawka320Band0BoxCap560130_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560130_0 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3448583735205613206610729953194920349940928109124371388276079460777148981663168488347467283975860851430805652752659197649124550509965502829204399831182629227646184622175781297452634323735442888677844234952483105516222177661803544501448741676056832 (-992991403460410419/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_1 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3444553128856388135144780028365674788474960975595231614088095815118289485429421311129018831567370481940692368411918751220259579302468648903440601418799771785934574955104756249346399750430039887947028841071532774672280030551154108046881172887372034 (-991830804412875831/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_2 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3452634762349038681021746311634122321983464097065226865522870538688380631212144555208623988409879747630488272554645124193983793893005126778412645714765934290648200132963792553521646306220791447143574132852763549314736051862061063531184239309160706 (-994157847060357777/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_3 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3453408330164046817006915794737493732353982815963843077429525107876504007273072461570979794312410004595371572344377244080636036360609886212445294101743070655751675215792787312208138356342401695157294234699386405416870625237731847011869506815373442 (-99438059134004301/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_4 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3453171719839405003320609360418861676576111172486239913027638890237975479572915257054570552449426794612397363418499404683248091303690039103444676474566270695701533099078847323978816917156431660159685127929927127290066152087609899704493106845647105 (-19886249386966209/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_5 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3453004732962338504703768557530262216158290619907792293354993765090505221305182403253783077644146135235087006363838884521508555981829939062373954362563019323566628379668440641896718781570241100773686547814120572267368165483419255798981141788819718 (-39770575237337949/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_6 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3451993148288393458189476209834081657629997848528951150898960786740870237521767298213478926879450140146787470486754986506231319693291467524113690552347888439414371318974442146428611830446531059935055821242708313604365012569775064518867126540013697 (-1987946207123559/500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_7 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3450457056557281673580494405774751223082044679856243442719512080133815930443140523828453835925636123544665625981482478434684511496486153515276978102293000221608137311850882163089485121164532550635939540726869269524562069610308479713737580212846849 (-9935308096728567/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_8 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3452027504190881654039724689597918052678502646137669168912316740991746908226886545699750331680488958876662812238707301342914271046393883014570850806779692919364291067770578914348557135690993223556144982773881659115588482333952077023112359081345288 (-993983005597091127/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_9 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3451711971664163799195680290224426631592967085083701471054537254631346648085255333294261158532530091397640597068948497241595012603193978772698170153172087760601024369991901730371861147008403724664661796764629006145421251333635572905621756629749890 (-9938921633606637/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_10 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3452244996067892235310282449476097920757226098376659923970393295656940892858214620222998631914746532498142911089338963395318758347533276830483189631471014080330985920044009349373817017098911140310995372034011075824986656268933990184793921441956102 (-994045628424687291/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_11 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3451114168542097353299645920739757161730820106635421348319062607962279266139288985115006323742637979243319938441648879727638004413179420377514395739987686913045703580284418802502253589344574313265454562624605415962768407559021557898112798911299846 (-7949760185902389/2000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560130_12 : ReplayLeaf 70 9 := (decodeReplayLeaf 16 3453916479748309282560380585089268208901542224162385016644317127209351180151457269819908440404854517013439057851832902337744670363159698019504840289759210690372874670666786330826530445903590883133493127983035525738379154698156012272493006594703622 (-994526910495559017/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560130 : ChartTree 70 9 :=
  .split 2 true
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band0BoxCap560130_0)
      (.split 0 true
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560130_1)
          (.leaf leaf_relativeHlawka320Band0BoxCap560130_2))
        (.leaf leaf_relativeHlawka320Band0BoxCap560130_3)))
    (.split 1 false
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band0BoxCap560130_4)
        (.leaf leaf_relativeHlawka320Band0BoxCap560130_5))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560130_6)
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560130_7)
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560130_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap560130_9))))
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560130_10)
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560130_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap560130_12)))))

private def supportIndex_relativeHlawka320Band0BoxCap560130 {n : ℕ} (start : ℕ) (h : start+n≤70)
    (j : Fin n) : Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560130_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560130.support (supportIndex_relativeHlawka320Band0BoxCap560130 0 (by decide) j)).witness).Valid supportGridRelative129d40n64 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560130_through70 : ∀ j : Fin 6, ((model_relativeHlawka320Band0BoxCap560130.support (supportIndex_relativeHlawka320Band0BoxCap560130 64 (by decide) j)).witness).Valid supportGridRelative129d40n64 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560130 : ∀ j, ((model_relativeHlawka320Band0BoxCap560130.support j).witness).Valid supportGridRelative129d40n64 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560130 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560130_through64 a
    rwa [hEq] at hValid
  by_cases ht70 : j.val<70
  · let a : Fin 6 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560130 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560130_through70 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560130_0_valid : leaf_relativeHlawka320Band0BoxCap560130_0.Valid model_relativeHlawka320Band0BoxCap560130 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560130_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_1_valid : leaf_relativeHlawka320Band0BoxCap560130_1.Valid model_relativeHlawka320Band0BoxCap560130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560130_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_2_valid : leaf_relativeHlawka320Band0BoxCap560130_2.Valid model_relativeHlawka320Band0BoxCap560130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560130_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_3_valid : leaf_relativeHlawka320Band0BoxCap560130_3.Valid model_relativeHlawka320Band0BoxCap560130 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560130_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_4_valid : leaf_relativeHlawka320Band0BoxCap560130_4.Valid model_relativeHlawka320Band0BoxCap560130 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560130_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_5_valid : leaf_relativeHlawka320Band0BoxCap560130_5.Valid model_relativeHlawka320Band0BoxCap560130 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560130_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_6_valid : leaf_relativeHlawka320Band0BoxCap560130_6.Valid model_relativeHlawka320Band0BoxCap560130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560130_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_7_valid : leaf_relativeHlawka320Band0BoxCap560130_7.Valid model_relativeHlawka320Band0BoxCap560130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560130_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_8_valid : leaf_relativeHlawka320Band0BoxCap560130_8.Valid model_relativeHlawka320Band0BoxCap560130 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560130_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_9_valid : leaf_relativeHlawka320Band0BoxCap560130_9.Valid model_relativeHlawka320Band0BoxCap560130 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560130_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_10_valid : leaf_relativeHlawka320Band0BoxCap560130_10.Valid model_relativeHlawka320Band0BoxCap560130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560130_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_11_valid : leaf_relativeHlawka320Band0BoxCap560130_11.Valid model_relativeHlawka320Band0BoxCap560130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560130_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560130_12_valid : leaf_relativeHlawka320Band0BoxCap560130_12.Valid model_relativeHlawka320Band0BoxCap560130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560130_12 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560130 : tree_relativeHlawka320Band0BoxCap560130.Valid model_relativeHlawka320Band0BoxCap560130 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band0BoxCap560130_0_valid,⟨⟨leaf_relativeHlawka320Band0BoxCap560130_1_valid,leaf_relativeHlawka320Band0BoxCap560130_2_valid⟩,leaf_relativeHlawka320Band0BoxCap560130_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560130_4_valid,leaf_relativeHlawka320Band0BoxCap560130_5_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560130_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560130_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560130_8_valid,leaf_relativeHlawka320Band0BoxCap560130_9_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560130_10_valid,⟨leaf_relativeHlawka320Band0BoxCap560130_11_valid,leaf_relativeHlawka320Band0BoxCap560130_12_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560130 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560130.orders model_relativeHlawka320Band0BoxCap560130.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560130,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560130.orders model_relativeHlawka320Band0BoxCap560130.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560130.orders model_relativeHlawka320Band0BoxCap560130.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560130.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560130_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_8_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560130.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560130.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560130,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560130.signs i (model_relativeHlawka320Band0BoxCap560130.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560130 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridRelative129d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative129d40n64,support_relativeHlawka320Band0BoxCap560130,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560130 valid_relativeHlawka320Band0BoxCap560130
private def cap_relativeHlawka320Band0BoxCap560131_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17527/25000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560131_1_valid : cap_relativeHlawka320Band0BoxCap560131_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560131_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560131_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996851311189/10000000000000:ℚ),(286949/50000000:ℚ),(80493/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560131_2_valid : cap_relativeHlawka320Band0BoxCap560131_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560131_2) (p:=(16/5:ℚ)) (caps:=![⟨(175277459/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560131_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(622117799413/625000000000:ℚ),(1708837/100000000:ℚ),(2624101/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560131_9_valid : cap_relativeHlawka320Band0BoxCap560131_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560131_9) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(23581643793/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(23581643793/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560131_10 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9965325587759/10000000000000:ℚ),(1708837/100000000:ℚ),(1708837/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560131_10_valid : cap_relativeHlawka320Band0BoxCap560131_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560131_10) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(23581643793/5000000000000:ℚ)⟩,⟨(23581643793/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(23581643793/5000000000000:ℚ),(23581643793/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560131_11 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(1986210631007/2000000000000:ℚ),(852419/50000000:ℚ),(1769683/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560131_11_valid : cap_relativeHlawka320Band0BoxCap560131_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560131_11) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(23581643793/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(23581643793/5000000000000:ℚ),(23581643793/5000000000000:ℚ)⟩,⟨(23581643793/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560131_12 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9919638841057/10000000000000:ℚ),(1769683/50000000:ℚ),(2617983/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560131_12_valid : cap_relativeHlawka320Band0BoxCap560131_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560131_12) (p:=(16/5:ℚ)) (caps:=![⟨(23581643793/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(23581643793/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560131 : ChartReplay 64 116 14 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative129d40n64 (by decide) (129/89:ℚ) 699666183577220028772080958980285958226297262999305658577746524735535595926620913605188248076737283695184138686365843453947159159174839037790343437809713647318941530910294512669351500771167611464520091456069190831773055273055015977342497427234704086362409868653404493749698283529278716359032847652730093055921900875578034758737273021477705478668666343175400794895262786899470424308102333426927364387478306126453300863539559293733310188735114521614050400417090489583206445800838252648361119073533188086582169566290769369576690401073871716925658611296041374686436616863850202084696607706582046485918476107870220703787460182588102822886157276222129897833871222921814248284086173291383513665123205322568224887617885808472155799376053483422179892369151601729573168560390782353553353125076519057436547854387029725507463970213162703851014325058476468405881782673054436522063219645431968372711747399348997288965123829328346591024060046085767659863894136534809912302765070474213464638947330080602385163082364003244414100930861046826530286328899815976131281814522050380950210040506877526790355450959128255999094022194394042211710032927086223062755824959113508004047405496987774333648209333832812208029576163377490970679112248103996050916671253985640602984037339825563337231136162555214510606922230919110265935343686318118211293871687815421397464003239009761353910208730405525892976501241599034351663502071094930392123182648151880081158385932093272439515686458446737650790056318055521366069482840002509637959910909555100395045360188689830761849212897634953680015046784261904969789885714164729274387549288326634103270574854876441838741651969556233226394807024296847567018923526313984724616281264171883470526176749738418824559916677868052431899345285613293202539560130549639701898758009879053175029974315343904336971404423178265819552620111231538152528819389686741523768527933335985575160163505415392291316554585079665464256233297435406878500253356557533917640585233127883757291040249718355997398048382869276515778745854963763386357116632525062024571378293407347229535512226976626709328458614910270271131756221394363067780265453786806553313814183198832544570579771803238918389732047690747806414985288308071827300243033616202780599907125360024570157473709056676692272966469350665773332277788964931043358297200643535720952123127433249391174754752946495051580136543698609137282234478900646375452183015915087429181223745017415353571061307731384505716836644031981004108478786273143682391781046955459978240291368621258410247150096678595932562305200749011878826532656116479693569284500004872025947950781468357707638763459636574803810744243261401092283720803781032030914006928650568599675617888924058014734662977954765224497420725291196552503871558352307750614464783570713586955387745301098059448043015626422505523796585435299391605205174893550757475319183378207463715519331545834543169910217380662821768116873808868340061466948894834390427453448555908113675871892622938702991329899027278915857959833543792494002335922137059 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560130_8,cap_relativeHlawka320Band0BoxCap560131_1,cap_relativeHlawka320Band0BoxCap560131_2,cap_relativeHlawka320Band0BoxCap560130_7,cap_relativeHlawka320Band0BoxCap560130_1,cap_relativeHlawka320Band0BoxCap560130_6,cap_relativeHlawka320Band0BoxCap560130_3,cap_relativeHlawka320Band0BoxCap560130_4,cap_relativeHlawka320Band0BoxCap560130_2,cap_relativeHlawka320Band0BoxCap560131_9,cap_relativeHlawka320Band0BoxCap560131_10,cap_relativeHlawka320Band0BoxCap560131_11,cap_relativeHlawka320Band0BoxCap560131_12,cap_relativeHlawka320Band0BoxCap560130_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560131_0 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452931697366752979065282026055147244887269366621301322232940766108555411136336431832597609363503281487063588237056293841696328155144973674629261381265403484813348107070085510190563050172194140615541638670772466844105432465602356874843707134378240 (-3976973504369529/1000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_1 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3453774081174463319312943673774403857880960659552474347969856101683196182728580592283606373686036305843615366386956768634350974114333434079449291019733845026376601090755545958213570595578377021324392277868563247748377053036402119870480115548487936 (-994485935955567003/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_2 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452799639424664608301665992764648116942420468456976580923647096642632708083786137860592804167307507098792229764001871548098446667775032223625119656164758987336626142117671106779400681697451422607444664667255097154250003007620134712925766159118467 (-39768213107205627/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_3 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3434328041286744148328216148902841452801852470205839394272596752950499645632322198390482007434299446572182894406694286453164934250264206582325601744644033121781648082663322298101038631510871099114355383172951802931179792402484863783167743788097665 (-988886583110572353/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_4 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452609965670366767968824365379493173627274852874176554346581448760873256506222340258219834941932121413436706730701511659679480758690425552180416743243473709419940707432923179545903804968766811151209875781128473985685729180745443164768327803367554 (-4970753563188279/1250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_5 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3453758479062567714791870474919354476280242558323307063338739390645853082849726252696941523825798549838470576125188783976550534426616802850005269991396843863959822802461549088189636425363972067216403348285477230904407916589267868660284468310528129 (-39779257068050613/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_6 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452799092439105661161984055374486798267564096719209574386285722402733396487159838443349391555594650933844941659748774137734946769675075182075486243234102438622585082379718343392777671268648428659074267532128315532107000141143140677751043318784129 (-497102586742820967/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_7 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3434327442207322444278675689687646138541745070277979155155839460394567586759038491197167175141567975897282159510931074062410976240215620854524368757990678219411102744039644248806270812456654122877035891188358087404902368991458563120580165692743809 (-988886403041179653/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_8 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452753718684644569078491083485560594066353323896053574480477932647467997997669741588802269653561931861300307935864299992528047064890197227676696986628010082475964712057357366092132353165568086777054318845395081031086512617557733920796004677738627 (-994192098883299903/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_9 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452753171699085621903621841801448214679955139331057761306262463346196261533224682171152292016398379732670252267135959860022431886926611696724453071498792509984169023751032023856737604305834160176356194716599566932108916876377638457637325850062977 (-497095974784931361/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_10 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3440635592236277815318091975464285400612229132952376697995776031047402073975841678781989004742056026875989839982262854083531889015121824647105838354907760864659921134567891728886235093406056310356539151802876578653217516344361434281106910840750209 (-990702785696354397/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_11 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452180217349553577986305024982225733855229781870114875895481831018376884809262327484052027766358413002754527317968536159313033410494022572487446967057541910148662883455164841546818647705334314484606491806421956270678017497084821630671455047274627 (-39761079448263579/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_12 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3451862705256050813713977530833053906019004983084004244988363635752853794055161589653811292516103467608243912868779721143796024827753575893272294292476403558770216680674906474096801129923236158246958287225041732716041086551814186311702377719996545 (-993935545480805997/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_13 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3435063476394214315231471227941898813226018106489716598975134683542069766638592999408757948614416357059866451332624646195698706254898202657271201646015456536216224670747869964599105743825063768257229811756339797933881305150042584849307915991347331 (-989098353158748297/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_14 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452179670363994630805334105778370036998696805838505373066849627460447164633818789063448227743829807691751370797571014348655159642857756155247178069143142097260227141618480772400509425965278580310867144512850030069774773728769881508502017518248065 (-994026817680514131/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_15 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3451862158270491866538431610220211698388857840854681563380698720886597856613418862286696813839940941167719524877097843520761811197196479567010912510528965072584430446145932950335473441114393188129775931396957557061950618543937827078789213748244609 (-993935384420881791/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_16 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3435062877314792611181930768726703499217616428413292255977598693793599287141919017225420774417667328738247571577147374772828419549255383848199697212579899414840022629418191546502606089445593044115682168513708720944226807027073849536617862105550977 (-19781963220284481/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_17 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3439721813789659490710335918480631168662681865836800915885554394571313014784204833422686153694481595437749745025575594168888173795475273725967988851879312721207834125372352481864981296125431957653278569738395139831781838913707021812443121188315265 (-30951239932886487/7812500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_18 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452609965670366767968824365379493173627274852874176554346581448760873256506222340258219834941932121413436706730701511659679480758690425552180416743243473710230961936589028204621108827510002197738860767521276971868247912344736394629602074146914432 (-994150714049837247/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_19 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3453758557203361451603110307530611539448888458493275015233956247820370297330518854515117191534563889529798126185190817104245296426245473469629200983277794719412811048355560558184935457959694546285154402485504354720465729855305217984836048780365952 (-248620358349459123/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_20 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452835193485995903584243324462661670050524784224753292922156396791371815130154069573360183993528844871829464609749896660820796120430914918504362587494654009172901848986453438658935679874629513185360765312777140102125376353764646753357244944679040 (-497107785809694471/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_21 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3434362319048437682172586610196524458568613413223452387551139139331974071807270458074943071383144579896177899631514085844892151253461332939593225112084666864746224985976324874097638666326167685909368306352425448808366714072520294250710860538663043 (-247224113402472993/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_22 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452765231428313094745747635426937032471855480282701900731425160504347061329271847077441358862707690634769839245150919997779238498841167139768235591666953428267488011469421293980235739653958022484462591504995535445844273482984201431084895016243328 (-994195420440953553/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_23 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452722827024029643579703781306057794512732255946355136596710386689940212293528232630147654978224580470387758144166214514986783547381608789775413895563904076490153817785181452493188078932281298101778272727145674668425467324069634869364835081715977 (-497091606983414961/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_24 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3453858733701442912929472666131896382362677726988007438335389714370269373458484448294272886728907184263811108776390215412529733395155092692965649233048955366606803774226342974966870513543174682950644938510040770820475357452391319122104123889746186 (-124313787225457467/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_25 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3453472327474444148618513616054057848088455980057121604040735384714674869339453511451436683145482251028090902895297518795481894897603641977048763339736311829195001564202972288808469845021349263189562742268379859031674758958137859050590721163329802 (-994399031098416177/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_26 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3448873689645718173146631527680376127607473348684106443042120696988383008165968724920477408795308609848674954631571797920238484667351409407547401813005979972894377047739888116903483619523797387162098173611251642240163460549429333119738530974871682 (-993074884941274167/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_27 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3449815077839597553934614381377630111072712833657238403086327103084105974763203160262985878345953279840992236155463745466668388079341029668503886764478138614090997488135223600594056100972692709261440088128797340164256551957482042377728622195740800 (-39733837798266639/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_28 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3444677633188377647024978219377315550688658283658047590333786878221917062658235499032734703746927523316175455292315939983985779283334323764197214554712998804919286969914929817201933187580557605832011210975267727646821188251349555240558919378731271 (-495933327286707381/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_29 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452811621013098093055043950018329628638710833441651558475479229335016439574956874211186017732795231337327782074355336389210003986328914146582385817008683095903485834957211264756577345926814119383580589582539430914996524596587298960629281334165767 (-994208788766834271/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_30 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3444366789109306835419843065901521431221564693495985603881250639275219472957091042392798058459520186756241381816019260232042828868397055258793681584120688483497733205728917940616963987126270513566223420211118321612772171764010593134802672567386375 (-3874129494522957/976562500000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_31 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3450046452731032310659458076692963265525115417993907227550062915941583839491765425358980567973047373498607913213136437899958834895046656333942883608463961720191861482151441445212753957044673481197266582526740516582969585606980842781185112671977733 (-124176570882984591/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_32 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452179670363994630805334105778370036998696805838505373066849627460447164633818789063448227743829807691751370797571014348655159642857756155247178069143142098055597964579552715093990850671841357534973411062027923635984956430125281149599803068895360 (-994026811023521097/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_33 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3451865856934747792692730816756779995415927075765866220106352403430841835538807526085092935182477273913949026120862680258234956548717516290292211331602809925824351681754601984909006408214209800405007222522599330565364957686111134129529574809731200 (-7951491671552853/2000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_34 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3435062877314792611181930768726703499217616428413292255977598693793599287141919017225420774417667328738247571554930316320480430272315112011218589071487753612976991371596681452600128566075977890167786228571695854865118010258955587154669868311289984 (-19781963319428481/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_35 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3453012833557996883300056994777911989595762329059799583172549760626921325396003227490731951749017489304531622656522112987235761775938552597080524868324928464488870727699601182997582294428115027478315460616764462513090377327727912421823240339128583 (-994266725150482143/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_36 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3452812141951726096978081553466810626662125747879805620504839580384711368712352591547663707790314588903755920938151148497187718840889649687576619104519957610072264218262636598965845030238114884094060415140721059984668440347194581567566915822092551 (-994208923590140949/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_37 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3446529413727795772661948497370070026088873931348664475942419250966453795078005660227975978059446842464819847574137263294809656491512997028219982726602547255063017714454572931340982505699439375778428900619391685447297075515621214120021413000315143 (-39695994563913009/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560131_38 : ReplayLeaf 116 14 := (decodeReplayLeaf 16 3449886472478505828948181233854594034750845838557788784181957494607452056090568146530273834546073070073458407643854898431361289959526645127305883721844646399078140334840550656439701262607426754659007573446977641303313203951110379496381761937146117 (-124170813567229173/31250000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560131 : ChartTree 116 14 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560131_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560131_1)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560131_2)))
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_3))
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560131_4)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560131_5)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560131_6)))
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_7)))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560131_8)
            (.leaf leaf_relativeHlawka320Band0BoxCap560131_9)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560131_10))
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_11)
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_12))
            (.leaf leaf_relativeHlawka320Band0BoxCap560131_13))
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_14)
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_15))
            (.leaf leaf_relativeHlawka320Band0BoxCap560131_16)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560131_17)))
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560131_18)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560131_19)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560131_20)))
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_21))
            (.leaf leaf_relativeHlawka320Band0BoxCap560131_22))
          (.split 1 true
            (.split 2 false
              (.split 0 false
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560131_23)
                  (.split 0 true
                    (.split 2 false
                      (.leaf leaf_relativeHlawka320Band0BoxCap560131_24)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560131_25))
                    (.leaf leaf_relativeHlawka320Band0BoxCap560131_26)))
                (.leaf leaf_relativeHlawka320Band0BoxCap560131_27))
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_28))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_29)
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_30))))
        (.leaf leaf_relativeHlawka320Band0BoxCap560131_31))
      (.split 2 true
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_32)
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_33))
            (.leaf leaf_relativeHlawka320Band0BoxCap560131_34))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_35)
              (.leaf leaf_relativeHlawka320Band0BoxCap560131_36))
            (.leaf leaf_relativeHlawka320Band0BoxCap560131_37)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560131_38)))

private def supportIndex_relativeHlawka320Band0BoxCap560131 {n : ℕ} (start : ℕ) (h : start+n≤116)
    (j : Fin n) : Fin 116 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560131_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560131.support (supportIndex_relativeHlawka320Band0BoxCap560131 0 (by decide) j)).witness).Valid supportGridRelative129d40n64 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560131_through116 : ∀ j : Fin 52, ((model_relativeHlawka320Band0BoxCap560131.support (supportIndex_relativeHlawka320Band0BoxCap560131 64 (by decide) j)).witness).Valid supportGridRelative129d40n64 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560131 : ∀ j, ((model_relativeHlawka320Band0BoxCap560131.support j).witness).Valid supportGridRelative129d40n64 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560131 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560131_through64 a
    rwa [hEq] at hValid
  by_cases ht116 : j.val<116
  · let a : Fin 52 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560131 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560131_through116 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560131_0_valid : leaf_relativeHlawka320Band0BoxCap560131_0.Valid model_relativeHlawka320Band0BoxCap560131 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560131_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_1_valid : leaf_relativeHlawka320Band0BoxCap560131_1.Valid model_relativeHlawka320Band0BoxCap560131 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560131_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_2_valid : leaf_relativeHlawka320Band0BoxCap560131_2.Valid model_relativeHlawka320Band0BoxCap560131 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_3_valid : leaf_relativeHlawka320Band0BoxCap560131_3.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560131_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_4_valid : leaf_relativeHlawka320Band0BoxCap560131_4.Valid model_relativeHlawka320Band0BoxCap560131 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560131_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_5_valid : leaf_relativeHlawka320Band0BoxCap560131_5.Valid model_relativeHlawka320Band0BoxCap560131 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560131_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_6_valid : leaf_relativeHlawka320Band0BoxCap560131_6.Valid model_relativeHlawka320Band0BoxCap560131 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_7_valid : leaf_relativeHlawka320Band0BoxCap560131_7.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560131_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_8_valid : leaf_relativeHlawka320Band0BoxCap560131_8.Valid model_relativeHlawka320Band0BoxCap560131 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560131_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_9_valid : leaf_relativeHlawka320Band0BoxCap560131_9.Valid model_relativeHlawka320Band0BoxCap560131 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560131_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_10_valid : leaf_relativeHlawka320Band0BoxCap560131_10.Valid model_relativeHlawka320Band0BoxCap560131 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_11_valid : leaf_relativeHlawka320Band0BoxCap560131_11.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560131_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_12_valid : leaf_relativeHlawka320Band0BoxCap560131_12.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560131_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_13_valid : leaf_relativeHlawka320Band0BoxCap560131_13.Valid model_relativeHlawka320Band0BoxCap560131 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560131_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_14_valid : leaf_relativeHlawka320Band0BoxCap560131_14.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560131_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_15_valid : leaf_relativeHlawka320Band0BoxCap560131_15.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560131_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_16_valid : leaf_relativeHlawka320Band0BoxCap560131_16.Valid model_relativeHlawka320Band0BoxCap560131 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560131_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_17_valid : leaf_relativeHlawka320Band0BoxCap560131_17.Valid model_relativeHlawka320Band0BoxCap560131 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_18_valid : leaf_relativeHlawka320Band0BoxCap560131_18.Valid model_relativeHlawka320Band0BoxCap560131 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560131_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_19_valid : leaf_relativeHlawka320Band0BoxCap560131_19.Valid model_relativeHlawka320Band0BoxCap560131 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560131_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_20_valid : leaf_relativeHlawka320Band0BoxCap560131_20.Valid model_relativeHlawka320Band0BoxCap560131 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_21_valid : leaf_relativeHlawka320Band0BoxCap560131_21.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_22_valid : leaf_relativeHlawka320Band0BoxCap560131_22.Valid model_relativeHlawka320Band0BoxCap560131 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560131_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_23_valid : leaf_relativeHlawka320Band0BoxCap560131_23.Valid model_relativeHlawka320Band0BoxCap560131 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560131_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_24_valid : leaf_relativeHlawka320Band0BoxCap560131_24.Valid model_relativeHlawka320Band0BoxCap560131 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560131_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_25_valid : leaf_relativeHlawka320Band0BoxCap560131_25.Valid model_relativeHlawka320Band0BoxCap560131 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_26_valid : leaf_relativeHlawka320Band0BoxCap560131_26.Valid model_relativeHlawka320Band0BoxCap560131 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560131_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_27_valid : leaf_relativeHlawka320Band0BoxCap560131_27.Valid model_relativeHlawka320Band0BoxCap560131 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560131_27 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_28_valid : leaf_relativeHlawka320Band0BoxCap560131_28.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_28 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_29_valid : leaf_relativeHlawka320Band0BoxCap560131_29.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560131_29 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_30_valid : leaf_relativeHlawka320Band0BoxCap560131_30.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_30 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_31_valid : leaf_relativeHlawka320Band0BoxCap560131_31.Valid model_relativeHlawka320Band0BoxCap560131 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560131_31 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_32_valid : leaf_relativeHlawka320Band0BoxCap560131_32.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560131_32 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_33_valid : leaf_relativeHlawka320Band0BoxCap560131_33.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560131_33 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_34_valid : leaf_relativeHlawka320Band0BoxCap560131_34.Valid model_relativeHlawka320Band0BoxCap560131 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_34 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_35_valid : leaf_relativeHlawka320Band0BoxCap560131_35.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560131_35 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_36_valid : leaf_relativeHlawka320Band0BoxCap560131_36.Valid model_relativeHlawka320Band0BoxCap560131 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560131_36 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_37_valid : leaf_relativeHlawka320Band0BoxCap560131_37.Valid model_relativeHlawka320Band0BoxCap560131 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560131_37 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560131_38_valid : leaf_relativeHlawka320Band0BoxCap560131_38.Valid model_relativeHlawka320Band0BoxCap560131 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560131) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560131_38 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560131 : tree_relativeHlawka320Band0BoxCap560131.Valid model_relativeHlawka320Band0BoxCap560131 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560131_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560131_1_valid,leaf_relativeHlawka320Band0BoxCap560131_2_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560131_3_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560131_4_valid,⟨leaf_relativeHlawka320Band0BoxCap560131_5_valid,leaf_relativeHlawka320Band0BoxCap560131_6_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560131_7_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560131_8_valid,leaf_relativeHlawka320Band0BoxCap560131_9_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560131_10_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560131_11_valid,leaf_relativeHlawka320Band0BoxCap560131_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560131_13_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560131_14_valid,leaf_relativeHlawka320Band0BoxCap560131_15_valid⟩,leaf_relativeHlawka320Band0BoxCap560131_16_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560131_17_valid⟩⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560131_18_valid,⟨leaf_relativeHlawka320Band0BoxCap560131_19_valid,leaf_relativeHlawka320Band0BoxCap560131_20_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560131_21_valid⟩,leaf_relativeHlawka320Band0BoxCap560131_22_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560131_23_valid,⟨⟨leaf_relativeHlawka320Band0BoxCap560131_24_valid,leaf_relativeHlawka320Band0BoxCap560131_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560131_26_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560131_27_valid⟩,leaf_relativeHlawka320Band0BoxCap560131_28_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560131_29_valid,leaf_relativeHlawka320Band0BoxCap560131_30_valid⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560131_31_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560131_32_valid,leaf_relativeHlawka320Band0BoxCap560131_33_valid⟩,leaf_relativeHlawka320Band0BoxCap560131_34_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560131_35_valid,leaf_relativeHlawka320Band0BoxCap560131_36_valid⟩,leaf_relativeHlawka320Band0BoxCap560131_37_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560131_38_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560131 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560131.orders model_relativeHlawka320Band0BoxCap560131.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560131,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560131.orders model_relativeHlawka320Band0BoxCap560131.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560131.orders model_relativeHlawka320Band0BoxCap560131.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560131.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560130_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560131_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560131_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560131_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560131_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560131_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560131_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560130_5_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560131.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560131.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560131,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560131.signs i (model_relativeHlawka320Band0BoxCap560131.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560131 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridRelative129d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative129d40n64,support_relativeHlawka320Band0BoxCap560131,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560131 valid_relativeHlawka320Band0BoxCap560131
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560130 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560131 p ha hb X h he ht

#print axioms solution
