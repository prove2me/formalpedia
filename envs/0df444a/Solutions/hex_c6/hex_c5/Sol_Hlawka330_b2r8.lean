-- Prove2me | solution 1 for Hlawka330.b2r8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:57:56.906421+00:00
-- url     : https://prove2.me/submissions/fcac2dc0-dd6f-4ff0-a695-478743ea1e81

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

def gridExponentsRelative273d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221730398324, 10221730398327), (10444879343477, 10444879343480), (10669434210821, 10669434210824),
  (10895382675428, 10895382675431), (11122712700653, 11122712700656), (11351412527295, 11351412527298), (11581470663317, 11581470663320),
  (11812875874086, 11812875874089), (12045617173106, 12045617173109), (12279683813197, 12279683813200), (12515065278118, 12515065278121),
  (12751751274571, 12751751274574), (12989731724606, 12989731724609), (13228996758361, 13228996758364), (13469536707153, 13469536707156),
  (13711342096867, 13711342096870), (13954403641659, 13954403641662), (14198712237925, 14198712237928), (14444258958543, 14444258958546),
  (14691035047358, 14691035047361), (14939031913909, 14939031913912), (15188241128375, 15188241128378), (15438654416732, 15438654416735),
  (15690263656115, 15690263656118), (15943060870362, 15943060870365), (16197038225744, 16197038225747), (16452188026864, 16452188026867),
  (16708502712715, 16708502712718), (16965974852897, 16965974852900), (17224597143975, 17224597143978), (17484362405983, 17484362405986),
  (17745263579049, 17745263579052), (18007293720162, 18007293720165), (18270446000042, 18270446000045), (18534713700140, 18534713700143),
  (18800090209734, 18800090209737), (19066569023138, 19066569023141), (19334143737010, 19334143737013), (19602808047746, 19602808047749),
  (19872555748976, 19872555748979), (20143380729141, 20143380729144), (20415276969152, 20415276969155), (20688238540131, 20688238540134),
  (20962259601228, 20962259601231), (21237334397507, 21237334397510), (21513457257906, 21513457257909), (21790622593260, 21790622593263),
  (22068824894393, 22068824894396), (22348058730264, 22348058730267), (22628318746177, 22628318746180), (22909599662049, 22909599662052),
  (23191896270725, 23191896270728), (23475203436354, 23475203436357), (23759516092806, 23759516092809), (24044829242146, 24044829242149),
  (24331137953144, 24331137953147), (24618437359844, 24618437359847), (24906722660155, 24906722660158), (25195989114508, 25195989114511),
  (25486232044528, 25486232044531), (25777446831765, 25777446831768), (26069628916444, 26069628916447), (26362773796268, 26362773796271),
  (26656877025239, 26656877025242)
]

def supportGridRelative273d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative273d80n64[i.val]!⟩

theorem supportGridValidRelative273d80n64 : supportGridRelative273d80n64.Valid (273/193:ℚ) (273/193:ℚ) := by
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
private def cap_relativeHlawka330Band2Box0080_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0080_0_valid : cap_relativeHlawka330Band2Box0080_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0080_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0080_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0080_1_valid : cap_relativeHlawka330Band2Box0080_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0080_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0080_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0080_2_valid : cap_relativeHlawka330Band2Box0080_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0080_2) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0080_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(39971/20000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0080_3_valid : cap_relativeHlawka330Band2Box0080_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0080_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0080_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0080_4_valid : cap_relativeHlawka330Band2Box0080_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0080_4) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0080_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0080_5_valid : cap_relativeHlawka330Band2Box0080_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0080_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0080_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0080_6_valid : cap_relativeHlawka330Band2Box0080_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0080_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0080_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9957402570101/10000000000000:ℚ),(475953/25000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0080_7_valid : cap_relativeHlawka330Band2Box0080_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0080_7) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0080 : ChartReplay 64 89 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n64 (by decide) (273/193:ℚ) 683688589516792971586890114648198369840926958210594313000069230436809396981965857566785158223044264755223310827640825848108313831418681160009206145734214042647400052264329093731903703593261126817462863779842260774568858590282315113951787958733185249854383233423417483680158352217253517057744676433765768635854399847538428121207140400582324665654156666831741283726313400691126090992989265819706423561501035650827822808062594755418021779650823894962247318146484836277289034924395774978899684797072467046151457631618307803293588090069480258948532323726247494110490868364105714354892069246281955545285378077179362190943372724113961342634527009154729238964725728157753948734433725740153816899719736652126006530763495557152702736611395814710561794947331527528122139327142437467917656057419955481726622981226900045692332803701272429594058036146508123323852070683617298118783949596626430251250631613132026900211422425409942451586751821868387593663096187751957355996292447439371894814191062796860566916534484655892492670216538844431476678309277120255166207242872844975205371440282808674521968047225427378470153452888316665232992397324001072814148392850213816645139418671571116526083214387695441654150573310864395904627749748031591006633730083592435573545350100051259216856246593928934259811145558373919932917041849377975040338046306634576748125139918585023474690679015256608194684130001628037188164405032532862093055518044123605320860239933776299251619630773875196682378954420866873150467890488780230291300696472927797908818435932626096059791340880661189743038126316569600132225504083216214190244378779607963980321470815684147575700369012478898261264505535131680799887810108286986100447777215747768023121904040165966779554971934848546007763621252208474717502246766492160144967776183881424104167235129588236142086388066710584794646994880353708510781276157365840669130698728410441171315029577077622092834255013527026331511617337647015817128958875942375162636611479420223168829923298774853278044234298170249955159043503450843754752858715627713224718842229674824522468930821264202211327501707767327822060200503759376170397818865012199354156612880382702496973658750356794723327503431331608309913346143599725979304731487115487174816036458615312482949719030082121738388818370639652540922466227540100109275772015320044241 j.val
  caps := ![cap_relativeHlawka330Band2Box0080_0,cap_relativeHlawka330Band2Box0080_1,cap_relativeHlawka330Band2Box0080_2,cap_relativeHlawka330Band2Box0080_3,cap_relativeHlawka330Band2Box0080_4,cap_relativeHlawka330Band2Box0080_5,cap_relativeHlawka330Band2Box0080_6,cap_relativeHlawka330Band2Box0080_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0080_0 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3833236144174221127210372012452239919490850387616097978037730194805267518882953230811438067164316721753704830542479454200231135657763557401076077363066658724308870413877596593835531821618129942254098085729093682940473488627025201509688858002260224 (-220749777859415367/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_1 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3832718461413074879791292594507384284294536427002416126362372426582362453662130023984493580714740027363899439093403536593855237376861517358614215563739181924961262476807453806362831816735278368741115991385428383895568639750765900987393625366356096 (-1724374752069207/390625000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_2 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3831853599103584907378456148209615142948927028161608893430421312297224662270718009627192963954044532259861226370357905420873344397812423965384407884793026396918123568450799914334048646025195276778400095390693392092473685451511072382480460218302721 (-220670161240995747/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_3 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3832228153976806449828147700528053733688337383419601589093397410817250258925200992875124682709200568432684927695091194192358456281660802899228224207113716304919796212912548859166029211031584700291442645489833158849360400768138105698752948264698112 (-44138345663714199/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_4 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3831735372082058348758744864963890947263992173868150692901116357367985607690773943277184979019856820510601299204007292980614592777513828905579632028600951331359723864847175001421176595171364666559929583669950220145822319154842585707483217566130304 (-55165837259439471/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_5 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3824895760465257592838741597614360071708649622561190067120040738698817543504798174256334215656013127123478936989199265559277773474655363401930039451128630189652013286780569530300063129113561025426113868411039531383470259157257833461894682210820226 (-220269472994669713/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_6 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3832991797910959876370357813470158837342579503274798097173785322970188621562530321567691672904804336697033009926969463840753600387271324517712755573896544340228405564026294682525666328579150301851268216065796773809096464734178442761578068764459265 (-220735712939392983/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_7 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3830517990603292925378408618720066530895935527705991663804811331956699648928710292194047660307529380876283753521855080583749305497589984097127908702360123697862698818406094090619975581707324444315401202842255266666553441069164251174241178853245185 (-3446769450649507/781250000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_8 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3832195907875759963488558760631217158522304925203091572819275713556968049685103862974366242363470754469931265702766167571230077524526303511775720689637548804894163533990892567272326722640185101638852682374876840137337248200038985018782926968914176 (-220689870062708903/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_9 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3832011130944562004678137394200939860352131053840020949822867997916557773668575765989036789755066679345898809364054118114734024040541047006784500183884074365577512005993635258209973606592719454356859012998062847103364300296011536742614155421745410 (-110339615545294279/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_10 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3832279466431622307468491641484701585074281108308506270135878997978241293770230708373691722415566053629832125299162949340695195009824066716495109412152689579373514636618722058913286596957831457512038140956173217421735830001233276203021764939677953 (-220694686640696281/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_11 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3832302309590441611568697903266538144438035883817861061469045863085423141951992825512004284571440461192500825556179065329037034319459605562686675696357754844786497935359129397871652449349318293444230493062363432078430613293560633181191345821647105 (-13793499961869767/3125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_12 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3832536080799562848361682460175886398218144535045662613280068668415877535283948478107259357898805020491356848657595081018565609754875421119262366475902046619273564343803060786135514060182985305183668484262754192475926512108592698791130618937147648 (-55177366347080061/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_13 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3832377376846674304743234876274089185850503038202021203898680576588745816899740162137310774640914853979363729805651665008808316392887179401164903917812476931467138864917147807311011695123258830229232157946185396097222283639412577966368949223751938 (-55175080994046943/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0080_14 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3832182597893826224021671539551296228045735931170794344996316030829934803793705155253750218777797605338588226303938023645164207649321662841417630250604332237657029453731149396097185307176076427648857669061189583374364802228298833230562153326329986 (-220689109876906113/50000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0080 : ChartTree 89 8 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0080_0)
            (.leaf leaf_relativeHlawka330Band2Box0080_1))
          (.leaf leaf_relativeHlawka330Band2Box0080_2))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band2Box0080_3)
          (.leaf leaf_relativeHlawka330Band2Box0080_4)))
      (.leaf leaf_relativeHlawka330Band2Box0080_5))
    (.split 0 true
      (.split 1 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0080_6)
            (.leaf leaf_relativeHlawka330Band2Box0080_7))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0080_8)
              (.leaf leaf_relativeHlawka330Band2Box0080_9))
            (.leaf leaf_relativeHlawka330Band2Box0080_10)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0080_11)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0080_12)
            (.leaf leaf_relativeHlawka330Band2Box0080_13))))
      (.leaf leaf_relativeHlawka330Band2Box0080_14))

private def supportIndex_relativeHlawka330Band2Box0080 {n : ℕ} (start : ℕ) (h : start+n≤89)
    (j : Fin n) : Fin 89 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0080_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0080.support (supportIndex_relativeHlawka330Band2Box0080 0 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0080_through89 : ∀ j : Fin 25, ((model_relativeHlawka330Band2Box0080.support (supportIndex_relativeHlawka330Band2Box0080 64 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0080 : ∀ j, ((model_relativeHlawka330Band2Box0080.support j).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0080 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0080_through64 a
    rwa [hEq] at hValid
  by_cases ht89 : j.val<89
  · let a : Fin 25 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0080 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0080_through89 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0080_0_valid : leaf_relativeHlawka330Band2Box0080_0.Valid model_relativeHlawka330Band2Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0080_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_1_valid : leaf_relativeHlawka330Band2Box0080_1.Valid model_relativeHlawka330Band2Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0080_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_2_valid : leaf_relativeHlawka330Band2Box0080_2.Valid model_relativeHlawka330Band2Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0080_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_3_valid : leaf_relativeHlawka330Band2Box0080_3.Valid model_relativeHlawka330Band2Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0080_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_4_valid : leaf_relativeHlawka330Band2Box0080_4.Valid model_relativeHlawka330Band2Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0080_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_5_valid : leaf_relativeHlawka330Band2Box0080_5.Valid model_relativeHlawka330Band2Box0080 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0080_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_6_valid : leaf_relativeHlawka330Band2Box0080_6.Valid model_relativeHlawka330Band2Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0080_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_7_valid : leaf_relativeHlawka330Band2Box0080_7.Valid model_relativeHlawka330Band2Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0080_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_8_valid : leaf_relativeHlawka330Band2Box0080_8.Valid model_relativeHlawka330Band2Box0080 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0080_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_9_valid : leaf_relativeHlawka330Band2Box0080_9.Valid model_relativeHlawka330Band2Box0080 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0080_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_10_valid : leaf_relativeHlawka330Band2Box0080_10.Valid model_relativeHlawka330Band2Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0080_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_11_valid : leaf_relativeHlawka330Band2Box0080_11.Valid model_relativeHlawka330Band2Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0080_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_12_valid : leaf_relativeHlawka330Band2Box0080_12.Valid model_relativeHlawka330Band2Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0080_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_13_valid : leaf_relativeHlawka330Band2Box0080_13.Valid model_relativeHlawka330Band2Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0080_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0080_14_valid : leaf_relativeHlawka330Band2Box0080_14.Valid model_relativeHlawka330Band2Box0080 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0080) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0080_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0080 : tree_relativeHlawka330Band2Box0080.Valid model_relativeHlawka330Band2Box0080 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0080_0_valid,leaf_relativeHlawka330Band2Box0080_1_valid⟩,leaf_relativeHlawka330Band2Box0080_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0080_3_valid,leaf_relativeHlawka330Band2Box0080_4_valid⟩⟩,leaf_relativeHlawka330Band2Box0080_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0080_6_valid,leaf_relativeHlawka330Band2Box0080_7_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0080_8_valid,leaf_relativeHlawka330Band2Box0080_9_valid⟩,leaf_relativeHlawka330Band2Box0080_10_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0080_11_valid,⟨leaf_relativeHlawka330Band2Box0080_12_valid,leaf_relativeHlawka330Band2Box0080_13_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0080_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0080 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0080.orders model_relativeHlawka330Band2Box0080.signs := by
    simpa only [model_relativeHlawka330Band2Box0080,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0080.orders model_relativeHlawka330Band2Box0080.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0080.orders model_relativeHlawka330Band2Box0080.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0080.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0080_0_valid
    · exact cap_relativeHlawka330Band2Box0080_1_valid
    · exact cap_relativeHlawka330Band2Box0080_2_valid
    · exact cap_relativeHlawka330Band2Box0080_3_valid
    · exact cap_relativeHlawka330Band2Box0080_4_valid
    · exact cap_relativeHlawka330Band2Box0080_5_valid
    · exact cap_relativeHlawka330Band2Box0080_6_valid
    · exact cap_relativeHlawka330Band2Box0080_7_valid
  have hExtra : model_relativeHlawka330Band2Box0080.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0080.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0080,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0080.signs i (model_relativeHlawka330Band2Box0080.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0080 p (17/5 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n64,support_relativeHlawka330Band2Box0080,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0080 valid_relativeHlawka330Band2Box0080
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(273/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0080 p ha hb X h he ht

#print axioms solution
