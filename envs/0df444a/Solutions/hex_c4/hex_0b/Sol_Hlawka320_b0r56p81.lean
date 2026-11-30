-- Prove2me | solution 1 for Hlawka320.b0r56p81
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:08:44.928278+00:00
-- url     : https://prove2.me/submissions/c840d19b-93f8-4e31-9e46-f1d6258ea600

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

def gridExponentsRelative517d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227068037759, 10227068037762), (10455707182872, 10455707182875), (10685904253713, 10685904253716),
  (10917646375027, 10917646375030), (11150920966385, 11150920966388), (11385715731251, 11385715731254), (11622018646591, 11622018646594),
  (11859817953016, 11859817953019), (12099102145405, 12099102145408), (12339859963988, 12339859963991), (12582080385857, 12582080385860),
  (12825752616887, 12825752616890), (13070866084023, 13070866084026), (13317410427937, 13317410427940), (13565375496014, 13565375496017),
  (13814751335654, 13814751335657), (14065528187871, 14065528187874), (14317696481181, 14317696481184), (14571246825745, 14571246825748),
  (14826170007775, 14826170007778), (15082456984162, 15082456984165), (15340098877348, 15340098877351), (15599086970391, 15599086970394),
  (15859412702250, 15859412702253), (16121067663244, 16121067663247), (16384043590707, 16384043590710), (16648332364806, 16648332364809),
  (16913926004525, 16913926004528), (17180816663809, 17180816663812), (17448996627844, 17448996627847), (17718458309493, 17718458309496),
  (17989194245853, 17989194245856), (18261197094948, 18261197094951), (18534459632538, 18534459632541), (18808974749046, 18808974749049),
  (19084735446598, 19084735446601), (19361734836161, 19361734836164), (19639966134792, 19639966134795), (19919422662976, 19919422662979),
  (20200097842056, 20200097842059), (20481985191756, 20481985191759), (20765078327781, 20765078327784), (21049370959505, 21049370959508),
  (21334856887730, 21334856887733), (21621530002520, 21621530002523), (21909384281112, 21909384281115), (22198413785883, 22198413785886),
  (22488612662394, 22488612662397), (22779975137487, 22779975137490), (23072495517446, 23072495517449), (23366168186220, 23366168186223),
  (23660987603688, 23660987603691), (23956948303994, 23956948303997), (24254044893917, 24254044893920), (24552272051301, 24552272051304),
  (24851624523527, 24851624523530), (25152097126031, 25152097126034), (25453684740869, 25453684740872), (25756382315316, 25756382315319),
  (26060184860513, 26060184860516), (26365087450152, 26365087450155), (26671085219193, 26671085219196), (26978173362624, 26978173362627),
  (27286347134251, 27286347134254)
]

def supportGridRelative517d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative517d160n64[i.val]!⟩

theorem supportGridValidRelative517d160n64 : supportGridRelative517d160n64.Valid (517/357:ℚ) (517/357:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (129/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2397743141239/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1660937809217/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12397743141239/10000000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12397743141239/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(129/40:ℚ)) ⟨12397743141239, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1757335118807/1250000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1757335118807/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(129/40:ℚ)) ⟨1757335118807, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (129/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2519243/2150000:ℚ),(6154277/2687500:ℚ),(709413/1000000:ℚ),(2397743141239/10000000000000:ℚ),(1660937809217/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560810_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560810_0_valid : cap_relativeHlawka320Band0BoxCap560810_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560810_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560810_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(9471/3125000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560810_1_valid : cap_relativeHlawka320Band0BoxCap560810_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560810_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560810_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(630731/25000000:ℚ),(9471/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560810_2_valid : cap_relativeHlawka320Band0BoxCap560810_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560810_2) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560810_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560810_3_valid : cap_relativeHlawka320Band0BoxCap560810_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560810_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560810_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560810_4_valid : cap_relativeHlawka320Band0BoxCap560810_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560810_4) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560810_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(1411941/100000000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560810_5_valid : cap_relativeHlawka320Band0BoxCap560810_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560810_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560810_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(630731/25000000:ℚ),(1411941/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560810_6_valid : cap_relativeHlawka320Band0BoxCap560810_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560810_6) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560810_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2486139936457/2500000000000:ℚ),(252081/10000000:ℚ),(252081/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560810_7_valid : cap_relativeHlawka320Band0BoxCap560810_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560810_7) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560810 : ChartReplay 64 99 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative517d160n64 (by decide) (517/357:ℚ) 5258464863163173145169647344613138585777828063239270455236385340581018758723195072409610440372122543249315012718011728296550153157600999768895387406043808790144074244793316669226877533880670056202662109631166300257500186255602184834571108866681750207043466946422161579282843641104186306913813096720402142238021994112956412436440858349645525789549534083598919150237826411461416137361922414640549264319309370255432593771977694865148860065573825163258108792304809692531209481016459566409879244912111076424499149232982572903931496609312096856422562753467424868349958845655768051517922035050752110771153078514938947372273983747236071319402447418868044500018393650261234854663835252712678597461424917036964282544878463741393589274702353809145335375671182177442609915330782024383049455426674961972670284591217104160217215249024324730515565647838494383068348265924626810136046674294840477079851790189951340285191867591197018897771839848101248940108471984751087252454534503643949141502951601762505919530003558469568815686163082768444776313897300666274495733267387052392769038861075036012521379692180352298713860802626809142187784921597569312525400363993455230864285604313386264765770688629399509602042351961923910949009036662771494140906231933296610206576180111927224400482304875690395011863244989683730414601500711603895222593121773411076636330002996892261904181262106456081397810828107973069771883021243315707397196413643768372374611178103633715409158312401961469803214808215157680434939583210609553774197279762905818802538148492214664515598049900509127069430586760119543627923973241226620803573208894908104700243418800160560885399363371891876963914478633678755415975568118914735452991616571221691005821353413531213415428375168040721656569746059189787405789698342821161625740622643807901957431592694115415483869419241523528696483338590189426757787566785003828034382223234962672902316497470164610825036655932557132022526502873641686116754530683458607602141566831226964994508131707644032961991435329236253370093263792185377305970119359090447701381692872726440319155601616228878800178070166041038599070460880829782301652025176393687845409552369439442366301231053266234259181335737699759017096545256405004237263215543115107270566057327223278709286060203018542380302317114162394784388569134272536125444938153100630342366650274246345212919608917369943643405000921997014104729018210794884456812368576219522822124146704383692112399143890267948779113191998483345280246543421823833482803424660282784681867723179023579457936677080286044027522998413820693743709151452618358656795327 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560810_0,cap_relativeHlawka320Band0BoxCap560810_1,cap_relativeHlawka320Band0BoxCap560810_2,cap_relativeHlawka320Band0BoxCap560810_3,cap_relativeHlawka320Band0BoxCap560810_4,cap_relativeHlawka320Band0BoxCap560810_5,cap_relativeHlawka320Band0BoxCap560810_6,cap_relativeHlawka320Band0BoxCap560810_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560810_0 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3498041908976303010858522538566337139428664695166250302692992086533044226185579859944457596646553769975691930163982112209052820176741918021764259312366246811544778110345112327409194581608675804749863952237333562676754620954365453072555010422001920 (-43310995222634288817003/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_1 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3496839738905462672504999139820650889565473784342060825128857684298662487117387455485168942465633302293280980931304429817929142455100359862927095273750990655902189334620166928306264098121476405856686219203014936267800522897315724279935768749986048 (-86592224298554246107997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_2 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3498445141520972584461870589635554608259062537715650409837366399915121744850632930539877714680919130929008244595558239174773682514862091840743331843793433359828377462217291890501951520491958416542988724816012847351485029475026283707199337388859520 (-541449861833247120023/134375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_3 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3497087028471970052574119623725845335526930581764657537249323130091631532480768515101121101002435609932476079750464250041702951874901106865476937334097380797651940908787856607121876044268294799961573124345335247017771663594184713835875837934883076 (-86598345983565462538323/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_4 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3482648693470274711339679996861368283983388242416069323491320158602637034410670472073391999910648935532512072155696991098447643854114318068588519722340792664206389270232098431548506751208288811928120962441568310054363901061589375024003528571166850 (-86240809724499624392003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_5 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3499317088595797463234437580917295423792988105077976639398133093976744268455108266568157106177231348978379748438303674705658022135063187274293247260266443907352277769165661475874011876276409351386225065223655551371373254408926392235688804790620420 (-21663392469443039865871/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_6 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3483105791069034567005961035823876475975370557001840796828508404919079418331839200509542980348825410119239750909417216679689833508312426368722343957585248627056408437404476439827997543292714100367214709326290070962371267713792894819657088873947266 (-1725042575133807741/430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_7 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3498866841339989597753837910999838056288303887568598816868253313936758748872311833748386637046287810952015446537519150657477433611065045356839344460406313415247037340927555199916343421061772807831776978912100806650531480989927676137482555317604608 (-86642418702490249957997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_8 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3497434260114175381153427475722060605082026800615256605373386828742282551006339309842814982043877556907665662380877256779216155896930071354819333034020882012641335849151564159209145500272020759267043155945761792359370502734426747990622775421907072 (-173213891888034207/43000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_9 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3498202931106084472963650824143880310974642513097092852049027404394397827855023977172384466976793693919851001611796456229547915659574041669297112386008185132946295547116045439546255355845837093148626238010832115295519274907159631805005245277589764 (-866259804935488347/215000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_10 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3499052764336168541379715401038162055477484412867178356359485828453972998945666100484882128008688645183160321584915282814102089557392175160966624218710679881200274049646118856157752791403099461472661019982438808015174576440896353764926281733165316 (-346588095039666297/86000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_11 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3497066737912426206558163545612099531340704584644891734986440510054959963344789027036609373567506719650908375518664651221856632903322776417987193378062375021339628257188158999210108437780188177117126333371099025425193715412674576851575550999056644 (-86597845593788298357997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_12 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3498271538723335370419375634815596601335064039403347442394126103166868197810157368941013886449130528347532109992698822562993073742891171468092634671098948539173875508367083857608919012428122549119416268680888434126535478961211597391851252840968322 (-86627677867183095505487/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_13 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3499119913325262332887601221861707908114247340823259774070209912068653942314853247582848619759102133643421565338252499506317754027957613644077904943623496706561299725181231797688299263887128559441320605274878815320974327390806653225644747214082304 (-86648686286589497798193/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_14 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3497547824734985316777875068649223537357459591754160907586727245128358428947525715085836602770758638260610227575348657651845446899985219975443312706565720875184776041609128863077492726743349274672799017649476864653728271873954245801888363340550272 (-1082621977522001609329/268750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_15 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3499291770978497148784325475813097248698077729927476922690102631965828429846190938124181077630643373089095048322305486640872725702303540733673902166651691712259317020153780934808213661963714663223822451987838945388988808171736396055937014000046340 (-1733058825002298297/430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560810_16 : ReplayLeaf 99 8 := (decodeReplayLeaf 16 3497776777261801971050335709023398089434964538750949477529916560493369041581643729598588284060462927775995135872483713397891892508393024609450722573902342535887669062076944782439387722013852550859061619534631664636082725134761893271355513130475650 (-21653856822704037590871/5375000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560810 : ChartTree 99 8 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560810_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560810_1))
            (.leaf leaf_relativeHlawka320Band0BoxCap560810_2))
          (.leaf leaf_relativeHlawka320Band0BoxCap560810_3))
        (.leaf leaf_relativeHlawka320Band0BoxCap560810_4))
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band0BoxCap560810_5)
        (.leaf leaf_relativeHlawka320Band0BoxCap560810_6)))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560810_7)
              (.leaf leaf_relativeHlawka320Band0BoxCap560810_8))
            (.leaf leaf_relativeHlawka320Band0BoxCap560810_9))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560810_10)
            (.leaf leaf_relativeHlawka320Band0BoxCap560810_11)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560810_12))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560810_13)
            (.leaf leaf_relativeHlawka320Band0BoxCap560810_14))
          (.leaf leaf_relativeHlawka320Band0BoxCap560810_15))
        (.leaf leaf_relativeHlawka320Band0BoxCap560810_16)))

private def supportIndex_relativeHlawka320Band0BoxCap560810 {n : ℕ} (start : ℕ) (h : start+n≤99)
    (j : Fin n) : Fin 99 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560810_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560810.support (supportIndex_relativeHlawka320Band0BoxCap560810 0 (by decide) j)).witness).Valid supportGridRelative517d160n64 (517/357:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560810_through99 : ∀ j : Fin 35, ((model_relativeHlawka320Band0BoxCap560810.support (supportIndex_relativeHlawka320Band0BoxCap560810 64 (by decide) j)).witness).Valid supportGridRelative517d160n64 (517/357:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560810 : ∀ j, ((model_relativeHlawka320Band0BoxCap560810.support j).witness).Valid supportGridRelative517d160n64 (517/357:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560810 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560810_through64 a
    rwa [hEq] at hValid
  by_cases ht99 : j.val<99
  · let a : Fin 35 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560810 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560810_through99 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560810_0_valid : leaf_relativeHlawka320Band0BoxCap560810_0.Valid model_relativeHlawka320Band0BoxCap560810 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560810_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_1_valid : leaf_relativeHlawka320Band0BoxCap560810_1.Valid model_relativeHlawka320Band0BoxCap560810 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560810_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_2_valid : leaf_relativeHlawka320Band0BoxCap560810_2.Valid model_relativeHlawka320Band0BoxCap560810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560810_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_3_valid : leaf_relativeHlawka320Band0BoxCap560810_3.Valid model_relativeHlawka320Band0BoxCap560810 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560810_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_4_valid : leaf_relativeHlawka320Band0BoxCap560810_4.Valid model_relativeHlawka320Band0BoxCap560810 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560810_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_5_valid : leaf_relativeHlawka320Band0BoxCap560810_5.Valid model_relativeHlawka320Band0BoxCap560810 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560810_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_6_valid : leaf_relativeHlawka320Band0BoxCap560810_6.Valid model_relativeHlawka320Band0BoxCap560810 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560810_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_7_valid : leaf_relativeHlawka320Band0BoxCap560810_7.Valid model_relativeHlawka320Band0BoxCap560810 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560810_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_8_valid : leaf_relativeHlawka320Band0BoxCap560810_8.Valid model_relativeHlawka320Band0BoxCap560810 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560810_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_9_valid : leaf_relativeHlawka320Band0BoxCap560810_9.Valid model_relativeHlawka320Band0BoxCap560810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560810_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_10_valid : leaf_relativeHlawka320Band0BoxCap560810_10.Valid model_relativeHlawka320Band0BoxCap560810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560810_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_11_valid : leaf_relativeHlawka320Band0BoxCap560810_11.Valid model_relativeHlawka320Band0BoxCap560810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560810_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_12_valid : leaf_relativeHlawka320Band0BoxCap560810_12.Valid model_relativeHlawka320Band0BoxCap560810 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560810_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_13_valid : leaf_relativeHlawka320Band0BoxCap560810_13.Valid model_relativeHlawka320Band0BoxCap560810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560810_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_14_valid : leaf_relativeHlawka320Band0BoxCap560810_14.Valid model_relativeHlawka320Band0BoxCap560810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560810_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_15_valid : leaf_relativeHlawka320Band0BoxCap560810_15.Valid model_relativeHlawka320Band0BoxCap560810 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560810_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560810_16_valid : leaf_relativeHlawka320Band0BoxCap560810_16.Valid model_relativeHlawka320Band0BoxCap560810 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560810_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560810 : tree_relativeHlawka320Band0BoxCap560810.Valid model_relativeHlawka320Band0BoxCap560810 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560810_0_valid,leaf_relativeHlawka320Band0BoxCap560810_1_valid⟩,leaf_relativeHlawka320Band0BoxCap560810_2_valid⟩,leaf_relativeHlawka320Band0BoxCap560810_3_valid⟩,leaf_relativeHlawka320Band0BoxCap560810_4_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560810_5_valid,leaf_relativeHlawka320Band0BoxCap560810_6_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560810_7_valid,leaf_relativeHlawka320Band0BoxCap560810_8_valid⟩,leaf_relativeHlawka320Band0BoxCap560810_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560810_10_valid,leaf_relativeHlawka320Band0BoxCap560810_11_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560810_12_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560810_13_valid,leaf_relativeHlawka320Band0BoxCap560810_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560810_15_valid⟩,leaf_relativeHlawka320Band0BoxCap560810_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560810 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(517/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560810.orders model_relativeHlawka320Band0BoxCap560810.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560810,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560810.orders model_relativeHlawka320Band0BoxCap560810.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560810.orders model_relativeHlawka320Band0BoxCap560810.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560810.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560810_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560810.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560810.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560810,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560810.signs i (model_relativeHlawka320Band0BoxCap560810.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560810 p (129/40 : ℝ) (517/160:ℚ) (517/357:ℚ) supportGridRelative517d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative517d160n64,support_relativeHlawka320Band0BoxCap560810,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560810 valid_relativeHlawka320Band0BoxCap560810
private def cap_relativeHlawka320Band0BoxCap560811_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560811_6_valid : cap_relativeHlawka320Band0BoxCap560811_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560811_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560811 : ChartReplay 64 145 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative517d160n64 (by decide) (517/357:ℚ) 3925476173468005117244676152121310204414164261179751537007283269979877029164790562730981615230661643089902527821234838230734973825288837999684367387024696657326250058522510730433098767117924140854929435300994456156721184646207978076785854036145372435203324237372624913313932747711320502256781882940815940120294332486873727300893686614564579419379222291384627026503124952203785510873094307383906686746001306493317562623293779160969043828657753649851178397994102428783323018818736799630251419880511234619548075231103349954521425591805164474110795837123619163111453008335035765471873122115936931701153679751522150496775211101286021785701133828614638663484252072072918819246850129871485464870619401953074548636223719754007925687429471088277209093239990674109051446304343043272269540259630484686176953754887432120102201550186682849952028570485364654828095663535021375363631886721153143081831952228047577094692294016727038811026950953816643215410329446556090188723845574918802212697589451487420811467000414643169358112069479030376391579629962607097655911202938077179176873386807634739550708106268065265920942909928606930500558948092475952752540537397792751913635768812742500192303237390627184650700207943054119528647321592185711146892153295129190619223806817126582021330055488584955569443646052411562106282647807917020039892889225723921787999070928691769910111309181108377419954567244448862821427946543026493667099529306345000972494994849041841108566599251938304792410065747645899010250694110634724360183919986549231702674610558593116694364618200828055236715025167588982456356862747946083724161965640254585189324825707964134345281822299057514354518236367607994963440253420084544863661886707787732170404973223661305884263059642576683899846632878272601075517168949932129993435895316700474305482538496950254607883597774020626851965824206247598183028536609996064963413276715209377784077597086145513067926405675487428588062486247449474497699979976782633282574443442872067452520162687528803412293925517209804738230656366110583234604414313147882734136128522317100619471115767282878214220580758034388122695994094966653003836940368640627582454465120697564494823564841092186955298017986091000456784652225552293733358162549005252701540508684722189964229196753160239326097287686589420300495844738296939341025659207334643374444366613996925101489287527083889642467142681999840337280708877977771211137746714322867935795940966822989283792935187292861299911936764470504785872241291203105095186060706756482957784557474622359163494437298142181211564083753460741737252943076828522409817752867890263828963086702055160938973842107328595953288166054093031919821386766364186018831701761765463015886157403090130932592357183600260130011292112061251416778243175597196591361344102437078464644287751786627873398290471176531647206195575043126580098405255611446129578887453780261516050054009387412569632021557972679968822488996192853392036816775783646074937064651423604672764046471958769113158233281441355658538307236921782815198219785901947032299108733848355891792131080362988287367298880621892194627381256036055907887923309326389876692933715188729163116090076479283247639503292848944292292396914514228821359305403257846679975578360671694465517392963849285918490125299858175728871292854783496045997515905132653621775994057340207003986793543951708946270455799039954477763172799579278613177015362503779279836766701711326965681018324843130398666543207135928654862594832755262500659186834733630657903612781148601486003920804261784244414927530704219322653861573288124165261232517703165926760397533277440823349183902754101958909534020751166431604032449239005643234648282941022908980595298593077292318726552328596442938620941601498068110208163779366479627211933003030288533169962721207633197052593 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560810_0,cap_relativeHlawka320Band0BoxCap560810_1,cap_relativeHlawka320Band0BoxCap560810_2,cap_relativeHlawka320Band0BoxCap560810_7,cap_relativeHlawka320Band0BoxCap560810_5,cap_relativeHlawka320Band0BoxCap560810_4,cap_relativeHlawka320Band0BoxCap560811_6,cap_relativeHlawka320Band0BoxCap560810_3,cap_relativeHlawka320Band0BoxCap560810_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560811_0 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3498317016665522310490486246945343119851167007842899372427256728088588859625755705454913868976640020751007177655572633175105524121374169144175858302686122142060489072941579547758432146538520511137782076908941713268733800310704925398960888605888768 (-43314401933348281507997/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_1 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3498159667153065295651821624864965760898783681938837143974137171784916917345812901901395401277232426023954371477789810134201031612748696386398271232078476610286693514397325241285455901194834835090607253083033395645477943903395070850444312733602048 (-541405677233675370023/134375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_2 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3497771619969389451528489503521226361360489661047691116106992922435885079533645556230526254255988257986149149384123697699373004069564428072990636845328365493217327312926084604101946408749310847270703349657588978651538967758710974972111417870368896 (-43307648949339598315163/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_3 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3497729710456801090084388570993175777850953564451882737427230729796946819581300557266722982466903244744294896236360626180610013769697687364895197026104305605888920877294886866796236763642012712582359017801668315538689871882352582711921029922705536 (-86614261931841601861677/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_4 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3497958454608166460834632705859398005685736545543277532612749790526961270875910456108353348053357087058530675166447058190079449421827744805520634672187110576959946319112814565381228431267792789514696218719621773158759569092294974613427870571483392 (-86619927058663354757997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_5 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3497898129915094005160209599866466018894918439472446536669183891992529157025643497321822307729389560621091143390082258255148886351485372164844933351509911824616441225441110154203643484710865688638228610641611552182445540252904634594421377558958336 (-86618432508088246357997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_6 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3497545610745818615025798477896809619993160038346380220347871240271647791601026150544193885997729128469938755248719040574335927407922047869807383889717648866181141209204055606496616955358472556533940053597399053998083496945562803494515422283317376 (-541310635609446026829/134375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_7 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3497543214428131807939187817938292128621060269168589429107025137188736446251993167121821274135529516045847881677812999419235030863180666745917847648401490603035732442874767667489383610174097605639602706325615321469928488904252345026299046220009600 (-270655130932413296273/67187500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_8 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3498200404553740963005537399986033678188172515035330771627707758172578298187948617808890319223243993352699136973347359578446253972346851528059625976529518766548204338830132451083328133764971520236951520530524313752158365174777159768185259299229952 (-43312958260311446793843/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_9 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3497763910077701493244028872245331326256843851633196517422535633995441752887784997795955990720499024476834081511252371279228177428111854889350319898384454645970808883498043720733150739364805803249315162184681763146113119937098615899492104634343552 (-86615106742598539942003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_10 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3497977130257965325351349550610883138895272052446227254690948435599439357994884513769988446499502882834294588185140672189932421284066476231368768897846651062837135592306449209212193134710643697734078151405593235433209226525850268218593834073116928 (-1082754835836458560717/268750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_11 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3497549413597799297184346760510762358866900497214765652166174915485338692160300960482091174413521679732238663783913621526458548383172925786175663890897705749666546533099327899223726258888415122350849997374062068297450383610999212244367673359315072 (-866097964355765553/215000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_12 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3498300502911027992024533694709730700811999671207736809451249090663987158263708808623664520504362383305620493278240279963823808151132050213198147993875798782649102092838165870013752104056891775237652132917814903209737591793430680831025386397946112 (-8662839863484652345251/2150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_13 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3498032245564761837866512686079320820244039469083410172957857050305729807589496537304136853490767811492258665089213585565614586759839169183448148692633722997677873467488794598469578935157733393567594665028489257927194825542072675580915328088330498 (-21655438006676583891791/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_14 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3498164407694576087234668774243487766214454175550502199317793844708640523773074185828743777377068090758183687160981908381784864747223927293020701747425809792691581290419121828238884567067222177285311540339239610021774773697867060832183655578521856 (-1732500508315638513/430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_15 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3498181598669285523594798651023144788257348455712789284135567012201273189777952321107264348848679575047710038002511565099538076635660576977807974127058484933345013127267182618569943643919446195780983193340697365512177284427842595740398899357339906 (-541409066510538842477/134375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_16 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3498928364191905293660164743034184458976171495523993621565314539753984965301870970841190719140252890498983790978994925437959057618032246644583361543299472379377894181476595414777348046160190186001645061757069480438610942915404512569275693252186242 (-86643942578641483855487/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_17 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3498890309625161998564775077602536096394512345224204299471917386002767926214799824154852231070942733319295855599808882282116302812883037896242691623042719988617309598356706745703036523716751175619708116616493571879019212242785833915917518402539781 (-43321500356900538792003/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_18 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3489857025447669041476619434309402069810277773950618165461189322675697574528740567236049657734202242558208142012507728455276569935572339924117083771205768672399426164960730568579933669954671524543716224896886530906153377118970068630126629576413314 (-86419310377141273421481/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_19 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3496861774609408635864825803422377134525175785021402476452969682508815138154811251847686860079159966139265392981557965856382803707509890745268387187538864605597863882900425985208627749844362473762007531837593360769958348351248990268708264273563909 (-86592767797012246005487/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_20 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3497904667694870113960725425837265453582706147564773206846871790672010443827620659562180650862963272808008314809645371828946883671517355820417649288630992018455513066462094556842795603091692249617483957777080768847997672801476909910063392455184645 (-86618594307701535792003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560811_21 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3495190316975923169717067011724230811438474956241855915523273904966110244782192178948201498635263751512647959633611291506495426814980674412713203009259158647630027956118808130183472975434922939421358565040027975583486097561449951064786352156254338 (-10818922356447752484129/2687500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560811 : ChartTree 145 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_3)))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_4)
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_7))))
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_9))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_10)
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_11)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_13))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_14)
              (.leaf leaf_relativeHlawka320Band0BoxCap560811_15)))))
      (.leaf leaf_relativeHlawka320Band0BoxCap560811_16))
    (.split 2 false
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band0BoxCap560811_17)
        (.leaf leaf_relativeHlawka320Band0BoxCap560811_18))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560811_19)
          (.leaf leaf_relativeHlawka320Band0BoxCap560811_20))
        (.leaf leaf_relativeHlawka320Band0BoxCap560811_21)))

private def supportIndex_relativeHlawka320Band0BoxCap560811 {n : ℕ} (start : ℕ) (h : start+n≤145)
    (j : Fin n) : Fin 145 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560811_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560811.support (supportIndex_relativeHlawka320Band0BoxCap560811 0 (by decide) j)).witness).Valid supportGridRelative517d160n64 (517/357:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560811_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560811.support (supportIndex_relativeHlawka320Band0BoxCap560811 64 (by decide) j)).witness).Valid supportGridRelative517d160n64 (517/357:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560811_through145 : ∀ j : Fin 17, ((model_relativeHlawka320Band0BoxCap560811.support (supportIndex_relativeHlawka320Band0BoxCap560811 128 (by decide) j)).witness).Valid supportGridRelative517d160n64 (517/357:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560811 : ∀ j, ((model_relativeHlawka320Band0BoxCap560811.support j).witness).Valid supportGridRelative517d160n64 (517/357:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560811 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560811_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560811 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560811_through128 a
    rwa [hEq] at hValid
  by_cases ht145 : j.val<145
  · let a : Fin 17 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560811 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560811_through145 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560811_0_valid : leaf_relativeHlawka320Band0BoxCap560811_0.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560811_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_1_valid : leaf_relativeHlawka320Band0BoxCap560811_1.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560811_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_2_valid : leaf_relativeHlawka320Band0BoxCap560811_2.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560811_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_3_valid : leaf_relativeHlawka320Band0BoxCap560811_3.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560811_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_4_valid : leaf_relativeHlawka320Band0BoxCap560811_4.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560811_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_5_valid : leaf_relativeHlawka320Band0BoxCap560811_5.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560811_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_6_valid : leaf_relativeHlawka320Band0BoxCap560811_6.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560811_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_7_valid : leaf_relativeHlawka320Band0BoxCap560811_7.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560811_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_8_valid : leaf_relativeHlawka320Band0BoxCap560811_8.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560811_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_9_valid : leaf_relativeHlawka320Band0BoxCap560811_9.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560811_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_10_valid : leaf_relativeHlawka320Band0BoxCap560811_10.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560811_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_11_valid : leaf_relativeHlawka320Band0BoxCap560811_11.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560811_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_12_valid : leaf_relativeHlawka320Band0BoxCap560811_12.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560811_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_13_valid : leaf_relativeHlawka320Band0BoxCap560811_13.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560811_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_14_valid : leaf_relativeHlawka320Band0BoxCap560811_14.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560811_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_15_valid : leaf_relativeHlawka320Band0BoxCap560811_15.Valid model_relativeHlawka320Band0BoxCap560811 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560811_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_16_valid : leaf_relativeHlawka320Band0BoxCap560811_16.Valid model_relativeHlawka320Band0BoxCap560811 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560811_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_17_valid : leaf_relativeHlawka320Band0BoxCap560811_17.Valid model_relativeHlawka320Band0BoxCap560811 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560811_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_18_valid : leaf_relativeHlawka320Band0BoxCap560811_18.Valid model_relativeHlawka320Band0BoxCap560811 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560811_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_19_valid : leaf_relativeHlawka320Band0BoxCap560811_19.Valid model_relativeHlawka320Band0BoxCap560811 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560811_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_20_valid : leaf_relativeHlawka320Band0BoxCap560811_20.Valid model_relativeHlawka320Band0BoxCap560811 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560811_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560811_21_valid : leaf_relativeHlawka320Band0BoxCap560811_21.Valid model_relativeHlawka320Band0BoxCap560811 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560811) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560811_21 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560811 : tree_relativeHlawka320Band0BoxCap560811.Valid model_relativeHlawka320Band0BoxCap560811 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560811_0_valid,leaf_relativeHlawka320Band0BoxCap560811_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560811_2_valid,leaf_relativeHlawka320Band0BoxCap560811_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560811_4_valid,leaf_relativeHlawka320Band0BoxCap560811_5_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560811_6_valid,leaf_relativeHlawka320Band0BoxCap560811_7_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560811_8_valid,leaf_relativeHlawka320Band0BoxCap560811_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560811_10_valid,leaf_relativeHlawka320Band0BoxCap560811_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560811_12_valid,leaf_relativeHlawka320Band0BoxCap560811_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560811_14_valid,leaf_relativeHlawka320Band0BoxCap560811_15_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560811_16_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560811_17_valid,leaf_relativeHlawka320Band0BoxCap560811_18_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560811_19_valid,leaf_relativeHlawka320Band0BoxCap560811_20_valid⟩,leaf_relativeHlawka320Band0BoxCap560811_21_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560811 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(517/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560811.orders model_relativeHlawka320Band0BoxCap560811.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560811,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560811.orders model_relativeHlawka320Band0BoxCap560811.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560811.orders model_relativeHlawka320Band0BoxCap560811.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560811.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560810_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560811_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560810_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560811.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560811.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560811,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560811.signs i (model_relativeHlawka320Band0BoxCap560811.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560811 p (129/40 : ℝ) (517/160:ℚ) (517/357:ℚ) supportGridRelative517d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative517d160n64,support_relativeHlawka320Band0BoxCap560811,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560811 valid_relativeHlawka320Band0BoxCap560811
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(517/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560810 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560811 p ha hb X h he ht

#print axioms solution
