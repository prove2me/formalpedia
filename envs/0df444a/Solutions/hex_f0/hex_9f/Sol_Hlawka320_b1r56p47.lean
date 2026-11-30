-- Prove2me | solution 1 for Hlawka320.b1r56p47
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:41:16.992809+00:00
-- url     : https://prove2.me/submissions/5d55c9a5-1853-4211-88c0-44c76a526b46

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

def gridExponentsRelative263d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225320702592, 10225320702595), (10452161957323, 10452161957326), (10680510753026, 10680510753029),
  (10910354383062, 10910354383065), (11141680433807, 11141680433810), (11374476773726, 11374476773729), (11608731543014, 11608731543017),
  (11844433143758, 11844433143761), (12081570230582, 12081570230585), (12320131701754, 12320131701757), (12560106690722, 12560106690725),
  (12801484558055, 12801484558058), (13044254883758, 13044254883761), (13288407459948, 13288407459951), (13533932283864, 13533932283867),
  (13780819551194, 13780819551197), (14029059649698, 14029059649701), (14278643153115, 14278643153118), (14529560815335, 14529560815338),
  (14781803564819, 14781803564822), (15035362499259, 15035362499262), (15290228880461, 15290228880464), (15546394129446, 15546394129449),
  (15803849821742, 15803849821745), (16062587682873, 16062587682876), (16322599584034, 16322599584037), (16583877537926, 16583877537929),
  (16846413694764, 16846413694767), (17110200338438, 17110200338441), (17375229882816, 17375229882819), (17641494868198, 17641494868201),
  (17908987957891, 17908987957894), (18177701934919, 18177701934922), (18447629698855, 18447629698858), (18718764262764, 18718764262767),
  (18991098750260, 18991098750263), (19264626392662, 19264626392665), (19539340526261, 19539340526264), (19815234589673, 19815234589676),
  (20092302121286, 20092302121289), (20370536756800, 20370536756803), (20649932226844, 20649932226847), (20930482354677, 20930482354680),
  (21212181053964, 21212181053967), (21495022326626, 21495022326629), (21779000260762, 21779000260765), (22064109028636, 22064109028639),
  (22350342884729, 22350342884732), (22637696163856, 22637696163859), (22926163279337, 22926163279340), (23215738721234, 23215738721237),
  (23506417054631, 23506417054634), (23798192917979, 23798192917982), (24091061021483, 24091061021486), (24385016145539, 24385016145542),
  (24680053139223, 24680053139226), (24976166918820, 24976166918823), (25273352466397, 25273352466400), (25571604828420, 25571604828423),
  (25870919114407, 25870919114410), (26171290495627, 26171290495630), (26472714203828, 26472714203831), (26775185530006, 26775185530009),
  (27078699823207, 27078699823210)
]

def supportGridRelative263d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative263d80n64[i.val]!⟩

theorem supportGridValidRelative263d80n64 : supportGridRelative263d80n64.Valid (263/183:ℚ) (263/183:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560470_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560470_0_valid : cap_relativeHlawka320Band1BoxCap560470_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560470_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560470_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(53801/20000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560470_1_valid : cap_relativeHlawka320Band1BoxCap560470_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560470_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560470_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(2328131/100000000:ℚ),(53801/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560470_2_valid : cap_relativeHlawka320Band1BoxCap560470_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560470_2) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560470_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560470_3_valid : cap_relativeHlawka320Band1BoxCap560470_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560470_3) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560470_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(648841/50000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560470_4_valid : cap_relativeHlawka320Band1BoxCap560470_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560470_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560470_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974284350339/5000000000000:ℚ),(58159/2500000:ℚ),(58159/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560470_5_valid : cap_relativeHlawka320Band1BoxCap560470_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560470_5) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560470_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(2328131/100000000:ℚ),(648841/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560470_6_valid : cap_relativeHlawka320Band1BoxCap560470_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560470_6) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560470_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560470_7_valid : cap_relativeHlawka320Band1BoxCap560470_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560470_7) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560470 : ChartReplay 64 146 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n64 (by decide) (263/183:ℚ) 315317756737673994777688334659498291104540230476389743491747514966569727234827800828448005988538175566316713227417121148171823212411730216771613494737710680434689247537665905953173570910174177616718560873215328808861494654607294934675476530189180737507038075181390571355202696268444000639019649887240205236441304220988238832679962633010231534147295704560036566750043257376098757424595129693232391729161744794753056120978045071599231356374813092678422933941184832866291236699995361073882713704679743540814864073936039216329368907592053692054775421941082678038913515064955306065438895593176471863141935560092864254846567828137754187904508271452455850998081049343238517125410900309656978737482750105204038623983635831505074019153905525008655045574130119507062435291925362152031863366048026578107301079886446479095861914807241776649228838788225159688217986354680569953275129764947151150875361393942824187685892033935796690962394736383620868812975742651815372111555371248671962066815511323296435632448965340752996124162629912854911151252594465860141868924162202020411358356378783259423104289432890907126434204963199218945069113208869261536774148672272785758202890667475351420065700355043222020559561222707914958764633443258225425943934073768473351713430558695942141984822735681936735857677683029162383252625016292808067673535977428879644758171782617405716246618736047417483119809064007185966117578758134955740222484958495106228259732386911775950056363211259434507864312868720209060657999806892523508467828269099013148319043335123299874368952773546209827007352230171921620423365227949242098924082282096368153282599843242184164703769619695362481816676427594545511968671365965429923856614928156405190607896450353621518684471858638882870221791011585253465894512519069459047271211166321591302205402717711031707801507903578767533938270678928739945489185264355446956192975157677406276136797401777548931143929287554775099410309852687368202992536909662120498641873046313753452667556831482362114897830785551376311869439654117864922893525718930160596400901835436744739071700359501087100099934119788333844427770030478086076223736355217203981660207809201713330313870751726929111230006600086954727331597680180126167798255507504001401726017151434339018692540275867745631868403074149962729074731224569012264520897490397870472745442995015305198768940013274877368587985421850909660877990286600926039257597605757690867432485251063344126867875204530126696354185928821799865502081653321686540827243842570593341218732952878090532273087483099447610859121382291220647639551330050028775025978064130364302879244623232793394865729329709631656300086307285181499882501298319852543924412078990281299807493338373679163731781522458666243411624180123051733832116667873303389884794118540307113251238570784861469111229228357422695155992807978537744737892504333681875009958841201384269224637534761212107489943620741740456876484911686703170149410499917614485674825851008480768436822729440437332720041922696757911651544251865985295383854970394299797851198569806819669474685013696734312089749855720098526403597901635035017532839511600303182830875156617419567777150101822483986146680484060462245848692307611670929998927902223310893114126221862667019788657459614872710647097821856268987497020084468035447979977217999138925080191113254247862080521013344068611189357614465253305280022051333664403863418907211836854656975533801631913070816607327216641641077873817863442227271025939639658863624572250293253672209953517307243067838513243582649999216516551944606452938617986798338382980264619307305539296242285797718132923489175468033689435014156121361964592593609265932987187351191116045430722982754030409574242398862318521094795217266854175393685267430897726831934035175210808551053026167249123079510531856132986916244974847924584 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560470_0,cap_relativeHlawka320Band1BoxCap560470_1,cap_relativeHlawka320Band1BoxCap560470_2,cap_relativeHlawka320Band1BoxCap560470_3,cap_relativeHlawka320Band1BoxCap560470_4,cap_relativeHlawka320Band1BoxCap560470_5,cap_relativeHlawka320Band1BoxCap560470_6,cap_relativeHlawka320Band1BoxCap560470_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560470_0 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3593498520763479248346520410818019692749466334133979587848385434515420545349533216551769016818968896494773744832229008052968266045609269549628310154076654106045527687974365772696358564174678789472442214747321341114836470257315970667623675616051329 (-1762125503938561385093187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_1 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3593058848561811260659935116265637751152153983604908677147473589219768588057366797771968131646455361855043261343012286162730122991024492162106437004505845458998366510778070796298423919105578568256340502140106512670158254887089817407223193909207169 (-1761909901120891663440393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_2 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592813095764255330883340113535345837692969612543914866838386640404057160505134886912202218906429897276084230763361182119713797285676950711874275840322386875410358237593286770516026460380743796120608597409997634081253761945796801212009589266915457 (-3523578774931858954823973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_3 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592720498923205321861248660054119150594762409896672763694325150941243600789289871569649327446729126038196542687157231001451433760912176097969485249063845557234268386190187647932594638317976026814170687612621318611030140036043688724188420908863617 (-3523487963008380951804759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_4 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592680647118196050857365498401652661378811550102141550969027993027229410664638776213743983805108814570616336214369569112496081896993355374416748371959640329478572560067365317679489812337931244673781414852662437288181618957498821725915609169899649 (-1761724446681425083418187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_5 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592206671107903249905564327573334479452200946254040771931073485065514946022026727029587268707290680745003755613212044102369445033013640805432195000299169729212214584039891869193009712975406225420680890589816757690493573924864498871153312594460801 (-3522984053936637266423973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_6 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592776890529639959253278540285463188721458178710793450630889868457503590722171251039589865648401493001993313922502162904900721910072233899596950391141735966714471376269438129641028903648298389802674241253047988690547464383941177678763531018588289 (-3523543207523458280739129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_7 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592437108309808275100285167984329971371073617821198937150127453281776390429364784533729305218345937636352828996465691169296487552328773181104705309084073691839457724915729409364406131654364461584482991331949007548967942168975631516994045472866433 (-704642005500662537203983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_8 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592101623833653743394512614685040925295268932699886436757490937582772614618230267576955465423720889801122554611657164183764161934814002838592639319403030288096336093185219716850180202261514296427343352741585476910945109320215429164352023788482689 (-3522881026795461189189129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_9 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592052525368005034865087491248677665140420424211238359894403100714864612519563480159085215207398912116660195188752357689570011914991882715049103015551227583628297194522966786342252500447873775348084743829185651538835856522853134776210368150364289 (-880708214608952084902893/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_10 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3593942047910991271079133995168317169655787070799617997140073615470250529778072299333475967618028274442988888345714597792886423259634540002064894152330749529718324145443713169191399415852954365131937418874609198835693982969404348476639669346070786 (-3524685965807196419256813/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_11 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592218235945434656492195852183739837775935151231710991858888758722809294244187225350865961493780748592760119773245790197108857038423469480370700458793465188617312431501858582300717912816222836972266701835960063612155527219867973831411274665914626 (-3522995387791090888087599/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_12 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3593040407334395141407099849349742564944897613754890031342160202294959190426801374730988511534461458567850828297733951273520258995153418402688304434170104429716603035542104401363025546115157061274783823447741538807470653282191249700836665539129602 (-3523801689456368606454759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_13 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3591248612877941416820759157879436760161958503430232631682352030403261979747995776298103184079495510199427389102221080899621996970133327919954934173263522593004599913586752128306587143795009695128477684213064090905169935330766065175772742225195266 (-880511103700168651290393/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_14 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3593410560276213849903071890121199057157901830190552836873219524686183058311377859340667842676642862636600623035920273543839069310910359068533514945427650393937209095352264238138904970615677972466019872164488014168702477511788414383323608451260546 (-88104119030251204875429/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_15 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3591693207949639864792915884106047315868299982731511775661132522804405794597857345212635985655595669719382041575788660624784324492283046040382031409010674071044528317304790552569108651953122625804384505183191510214158190528118606046331108687970434 (-1761240218559619604040393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_16 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3593014490637673767852181687317785414545454790998477593780079727034197337480365585207094854044975493826956576874779339095250656821491413329374192132381519322487743687534376787537702087576454221848312575623145040992614929335620777602244721580404997 (-3523776275522542636823973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_17 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3591252676199236508064998765497197513254182094305376674226230618825366283065107029575300044069580502717942547584775571446039295796405340643633618146381422026244578371048614541662238293793569400299824701850967315414790481717558621568043028037988613 (-880512103822470777315393/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_18 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592218782930993794523113538653829482984378582801667473470045333381676184365318254255811741535349492100800437889722391196143562938605421154604028251802855339875786840457269101599155886324820434670195878746939037711759133328639730903934944284471554 (-3522995923121285626404759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_19 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3592218782930993794523113538653829482984378582801667473470045333381676184365318254255811741535349492100800437889722391196143562938605421154604028251802855339875786840457268907033133069143315553241434507523099937828409730438557772192465387424280834 (-3522995901558708894623973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_20 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3593270740348574643223030451905407767493310312477607088557738016506763876057985131546451983139651785998555639754923173039013111870820361999901704733910078932096728465117462320656833721676224783968649931517971732125605816454216507980492134847049986 (-440503449362783640215841/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_21 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3593754692333586092400538226651204267942534509040420792660640218244112097030534599717040863118716288546219928659014078401596664911608466735289049750182945332942687094372946436732753696867012621406872041562750399663663155195710100332003756847067266 (-3524502193999970938839129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_22 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3593246516702392666317084061089129648156727839984339682473119348948270293510914809701924356819967842001933419483646805922274713024704486627002201695740213169281010951890648643538210073218353762148178525279274124632507937200750020995853822563414277 (-1762001908226200471103757/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560470_23 : ReplayLeaf 146 8 := (decodeReplayLeaf 16 3593427725203992963560747617848580939610720877039104326122484124721899908191661082564617322064461872875311360544636518685466303835509867429964926248402410835974943232549737774835155352154650800428499294424116069365934904311113578197520121118552327 (-3524181527332972786689129/851500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560470 : ChartTree 146 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560470_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560470_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560470_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560470_7))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560470_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560470_9))))
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_11))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_12)
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_13)))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_14)
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_15))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_16)
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_17))))
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_18)
              (.leaf leaf_relativeHlawka320Band1BoxCap560470_19))
            (.leaf leaf_relativeHlawka320Band1BoxCap560470_20))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560470_21)
            (.leaf leaf_relativeHlawka320Band1BoxCap560470_22)))))
    (.leaf leaf_relativeHlawka320Band1BoxCap560470_23)

private def supportIndex_relativeHlawka320Band1BoxCap560470 {n : ℕ} (start : ℕ) (h : start+n≤146)
    (j : Fin n) : Fin 146 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560470_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560470.support (supportIndex_relativeHlawka320Band1BoxCap560470 0 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560470_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560470.support (supportIndex_relativeHlawka320Band1BoxCap560470 64 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560470_through146 : ∀ j : Fin 18, ((model_relativeHlawka320Band1BoxCap560470.support (supportIndex_relativeHlawka320Band1BoxCap560470 128 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560470 : ∀ j, ((model_relativeHlawka320Band1BoxCap560470.support j).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560470 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560470_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560470 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560470_through128 a
    rwa [hEq] at hValid
  by_cases ht146 : j.val<146
  · let a : Fin 18 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560470 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560470_through146 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560470_0_valid : leaf_relativeHlawka320Band1BoxCap560470_0.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560470_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_1_valid : leaf_relativeHlawka320Band1BoxCap560470_1.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560470_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_2_valid : leaf_relativeHlawka320Band1BoxCap560470_2.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560470_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_3_valid : leaf_relativeHlawka320Band1BoxCap560470_3.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560470_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_4_valid : leaf_relativeHlawka320Band1BoxCap560470_4.Valid model_relativeHlawka320Band1BoxCap560470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560470_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_5_valid : leaf_relativeHlawka320Band1BoxCap560470_5.Valid model_relativeHlawka320Band1BoxCap560470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560470_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_6_valid : leaf_relativeHlawka320Band1BoxCap560470_6.Valid model_relativeHlawka320Band1BoxCap560470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560470_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_7_valid : leaf_relativeHlawka320Band1BoxCap560470_7.Valid model_relativeHlawka320Band1BoxCap560470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560470_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_8_valid : leaf_relativeHlawka320Band1BoxCap560470_8.Valid model_relativeHlawka320Band1BoxCap560470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560470_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_9_valid : leaf_relativeHlawka320Band1BoxCap560470_9.Valid model_relativeHlawka320Band1BoxCap560470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560470_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_10_valid : leaf_relativeHlawka320Band1BoxCap560470_10.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560470_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_11_valid : leaf_relativeHlawka320Band1BoxCap560470_11.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560470_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_12_valid : leaf_relativeHlawka320Band1BoxCap560470_12.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560470_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_13_valid : leaf_relativeHlawka320Band1BoxCap560470_13.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560470_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_14_valid : leaf_relativeHlawka320Band1BoxCap560470_14.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560470_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_15_valid : leaf_relativeHlawka320Band1BoxCap560470_15.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560470_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_16_valid : leaf_relativeHlawka320Band1BoxCap560470_16.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560470_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_17_valid : leaf_relativeHlawka320Band1BoxCap560470_17.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560470_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_18_valid : leaf_relativeHlawka320Band1BoxCap560470_18.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560470_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_19_valid : leaf_relativeHlawka320Band1BoxCap560470_19.Valid model_relativeHlawka320Band1BoxCap560470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560470_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_20_valid : leaf_relativeHlawka320Band1BoxCap560470_20.Valid model_relativeHlawka320Band1BoxCap560470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560470_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_21_valid : leaf_relativeHlawka320Band1BoxCap560470_21.Valid model_relativeHlawka320Band1BoxCap560470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560470_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_22_valid : leaf_relativeHlawka320Band1BoxCap560470_22.Valid model_relativeHlawka320Band1BoxCap560470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560470_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560470_23_valid : leaf_relativeHlawka320Band1BoxCap560470_23.Valid model_relativeHlawka320Band1BoxCap560470 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560470) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560470_23 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560470 : tree_relativeHlawka320Band1BoxCap560470.Valid model_relativeHlawka320Band1BoxCap560470 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560470_0_valid,leaf_relativeHlawka320Band1BoxCap560470_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560470_2_valid,leaf_relativeHlawka320Band1BoxCap560470_3_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560470_4_valid,leaf_relativeHlawka320Band1BoxCap560470_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560470_6_valid,leaf_relativeHlawka320Band1BoxCap560470_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560470_8_valid,leaf_relativeHlawka320Band1BoxCap560470_9_valid⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560470_10_valid,leaf_relativeHlawka320Band1BoxCap560470_11_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560470_12_valid,leaf_relativeHlawka320Band1BoxCap560470_13_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560470_14_valid,leaf_relativeHlawka320Band1BoxCap560470_15_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560470_16_valid,leaf_relativeHlawka320Band1BoxCap560470_17_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560470_18_valid,leaf_relativeHlawka320Band1BoxCap560470_19_valid⟩,leaf_relativeHlawka320Band1BoxCap560470_20_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560470_21_valid,leaf_relativeHlawka320Band1BoxCap560470_22_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560470_23_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560470 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560470.orders model_relativeHlawka320Band1BoxCap560470.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560470,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560470.orders model_relativeHlawka320Band1BoxCap560470.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560470.orders model_relativeHlawka320Band1BoxCap560470.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560470.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560470_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560470.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560470.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560470,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560470.signs i (model_relativeHlawka320Band1BoxCap560470.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560470 p (131/40 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n64,support_relativeHlawka320Band1BoxCap560470,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560470 valid_relativeHlawka320Band1BoxCap560470
private def cap_relativeHlawka320Band1BoxCap560471_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560471_4_valid : cap_relativeHlawka320Band1BoxCap560471_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560471_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560471 : ChartReplay 64 59 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n64 (by decide) (263/183:ℚ) 1520637941005919125592090189938514395675161395114600485721565774220162358044597169937998947631178625721449355718484003551597468935736139138019552941475585374913161255562964053432704474233849756545924353309520122514082342364554807870001046679345312352668869628128423796290794941532726042095814362646662605096251544883730458279535902564581493453308560338680253741024052958610089420463448332511090308738149761762243022302038628224163062531911569004026012470655351196714189401056041165771183293659226787447461431920288591141759849620068128419277087559194094983990583186906285428762035949564816380904791155710861621601776985998660096241370729390122121442530566159033496177831757766513574571817049057046176557458177642370852110197216786917643382387780645653307781797628681215468861886847622902717006472607740098564721306688142444975659474639149914495298184414802642308979693722145723002356074886126325787588439393935004400069866197087631382301603386645528878641497760580828694392296484363310533267236762357312662906599457611176069434473307139493881112813204415996756860344329380454612503199099321750676265548467199590660806057801231277288866701178957671088290940866098956163343530389669805304557073435326885499625724207161320202848916116504107285069331649090763059854637486472436398573754891842116388902311712107711300330316603859265117727996871131725455992130409002171825935332341923719596044428185063055207317944891238610281745131447796839882986296967013635712016429079393529062988510917022251772253912477064599384208444415219293819 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560470_3,cap_relativeHlawka320Band1BoxCap560470_0,cap_relativeHlawka320Band1BoxCap560470_2,cap_relativeHlawka320Band1BoxCap560470_6,cap_relativeHlawka320Band1BoxCap560471_4,cap_relativeHlawka320Band1BoxCap560470_7,cap_relativeHlawka320Band1BoxCap560470_4,cap_relativeHlawka320Band1BoxCap560470_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560471_0 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3593745914517711513903467187497451496428077997319583735314780858087805958546870294167047919914566161169260780155084395427147953130649005413412375841169229412790394210940621619226023120262565803733875672076510509715905210736083673786830311222112512 (-3524493605602306821129561/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560471_1 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3593334086485687514266835444800687071178913610999310897635728929590667146391184626757450186669556224643705972859655602966178207962360988037837316989718736168554193726118285759110543257609581830031438499292330316554453893462788617221185647558750464 (-88102243007531468336679/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560471_2 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3585986898317114877762117854809087830851547409700198368661864405458820873538359052889037233192776597839716772170085525078082111705514453201274995524068514387190051273134307292319121583124523964069074753209378074673836569390689763393165329872920704 (-3516884125908830814039129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560471_3 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3593846403578969990371674250496704403899863630350192290069305042429138276372122227431918302266014252150157666736439420965556276864547496625904960199384943740054590879736339173511747855279606059776665981815140652001600851412744321830186698029101317 (-881148055466271906683079/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560471_4 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3593597030257952658961069177452419715944769285209914563202092459572361656162432518590839263587997781669859740624997701444757701378188381134946066932848943095550751379444903386514438775910246745283223782661020512716144498527507512983848351982907648 (-88108689791238135634179/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560471_5 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3592731386540521740293978571266234429592723945570471665915432027685188496510426805958115081474577429462657941359888808600154084539544442797608427196023403665754981930963846114026015197488058905680438359496455098642107199673381608735925802382356736 (-3523498648714396397973973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560471_6 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3592536112695977196154995050500202230595955353463448678686128925104701816330294119358496342711875411247580445492194906629387977048683767127229197404767847521545768360531301175669181283960579159411956629469533400072786995491245138014974477240856832 (-3523307109728782431054759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560471_7 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3593399542424241306751441938287977494155258263589027066865265989222412341898704567079069298451865783540592761435605702393122075643949930551575461563462270021646214649571234574539219601740457970964112825336265310575154742800302805492515561783451776 (-3524153844207971514085071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560471_8 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3591039195549658539177315743219267110827825580557173268557934936195512450986027475340243747389398027379662103695481330515329547607042402264929110938360501250597599073066350092605696426551875200931616344005351277118173953054164434259076310861836544 (-1760919553611049226915393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560471_9 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3592651161991875866626848577754798548717304820504890669664996474863980018175685259510423576140085515216214184377209673706475102117487064007041127052521598669763054160035664491103302777556765822470028443205153497835051713309535444543853672713122048 (-440427496794264621140841/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560471_10 : ReplayLeaf 59 8 := (decodeReplayLeaf 16 3591739102642728846343658921593017280302377048598744737012980338485079185880949184280001505892593378626102696950987974331458378728167511926003254433145382767547269387130678743411125846522153197203694995840334708970976163802775677072437413338558592 (-1761262741662435533093913/425750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560471 : ChartTree 59 8 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560471_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560471_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560471_2))
      (.leaf leaf_relativeHlawka320Band1BoxCap560471_3))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560471_4)
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560471_5)
            (.leaf leaf_relativeHlawka320Band1BoxCap560471_6)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560471_7))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560471_8)
          (.leaf leaf_relativeHlawka320Band1BoxCap560471_9))
        (.leaf leaf_relativeHlawka320Band1BoxCap560471_10)))

private theorem support_relativeHlawka320Band1BoxCap560471 : ∀ j, ((model_relativeHlawka320Band1BoxCap560471.support j).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560471_0_valid : leaf_relativeHlawka320Band1BoxCap560471_0.Valid model_relativeHlawka320Band1BoxCap560471 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560471_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560471_1_valid : leaf_relativeHlawka320Band1BoxCap560471_1.Valid model_relativeHlawka320Band1BoxCap560471 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560471_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560471_2_valid : leaf_relativeHlawka320Band1BoxCap560471_2.Valid model_relativeHlawka320Band1BoxCap560471 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560471_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560471_3_valid : leaf_relativeHlawka320Band1BoxCap560471_3.Valid model_relativeHlawka320Band1BoxCap560471 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560471_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560471_4_valid : leaf_relativeHlawka320Band1BoxCap560471_4.Valid model_relativeHlawka320Band1BoxCap560471 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560471_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560471_5_valid : leaf_relativeHlawka320Band1BoxCap560471_5.Valid model_relativeHlawka320Band1BoxCap560471 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560471_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560471_6_valid : leaf_relativeHlawka320Band1BoxCap560471_6.Valid model_relativeHlawka320Band1BoxCap560471 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560471_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560471_7_valid : leaf_relativeHlawka320Band1BoxCap560471_7.Valid model_relativeHlawka320Band1BoxCap560471 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560471_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560471_8_valid : leaf_relativeHlawka320Band1BoxCap560471_8.Valid model_relativeHlawka320Band1BoxCap560471 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560471_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560471_9_valid : leaf_relativeHlawka320Band1BoxCap560471_9.Valid model_relativeHlawka320Band1BoxCap560471 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560471_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560471_10_valid : leaf_relativeHlawka320Band1BoxCap560471_10.Valid model_relativeHlawka320Band1BoxCap560471 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560471) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560471_10 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560471 : tree_relativeHlawka320Band1BoxCap560471.Valid model_relativeHlawka320Band1BoxCap560471 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560471_0_valid,leaf_relativeHlawka320Band1BoxCap560471_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560471_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560471_3_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560471_4_valid,⟨leaf_relativeHlawka320Band1BoxCap560471_5_valid,leaf_relativeHlawka320Band1BoxCap560471_6_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560471_7_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560471_8_valid,leaf_relativeHlawka320Band1BoxCap560471_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560471_10_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560471 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560471.orders model_relativeHlawka320Band1BoxCap560471.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560471,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560471.orders model_relativeHlawka320Band1BoxCap560471.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560471.orders model_relativeHlawka320Band1BoxCap560471.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560471.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560470_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560471_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560471.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560471.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560471,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560471.signs i (model_relativeHlawka320Band1BoxCap560471.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560471 p (131/40 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n64,support_relativeHlawka320Band1BoxCap560471,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560471 valid_relativeHlawka320Band1BoxCap560471
private def model_relativeHlawka320Band1BoxCap560472 : ChartReplay 64 76 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n64 (by decide) (263/183:ℚ) 93888563337015416466642527858686402546319108462992062279243008993963013795072183876364762907499535279834421821129186999371079670222501339461114094087812929165903473006451393022386426444293256474479502293052543450105976113665189150530318439228429646351406634284709227992954938137153463745662170689109682563939606338473964921371453663712259080487524512629519024729008931109893280730023751666210249017152611089419439007601113852587364545376091913806250691889380296242710675173187305060256765451854423165417509436777363310830247780570425567303531491394457907253075433093127656243572706999580222782626444657641180149740757429020441986089191640614337732043236533736407203696619410315670776076324609651229691210429902712183538563425685154556925979989698615127241499601484523429904273565189115311901968989265448284126575721646142708399939065606573430185865233007162654829648784705772436458416840894802549893679551397429643032770607039514568606093768755805330646351870391827436886525570588068423239248117583075791175289669468111096230067835221038432236019494905336257824311294757463272405702706371974284620751644198013075420620385898871788086903846990580810200227974849604076674572636762959743892416115322980292531720349563708615881383354475434221163322499355281984574085970901202345227751023246256496469414307143308893334808017484233843699692400948180694284813440452285235648976635955081505263966092423161231102711325671218578735843802723692834143375018027093530528901254818005546727648670801895176082134850641345039238369142097430872326895069638495797543180393650684446023479953519180114057594327675400095619153366903129524022022288769150280642247248509889299317984802972423675548057320725277330625593300365391037047051255976495346576504682671839130563673912446338425621715524384640383519080327107199517111309542191728900970031433443045185916158233685815922937650953029183855268611443558559260377034894344989500661651946284467951286914974163326001099329348548717715912558180 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560470_0,cap_relativeHlawka320Band1BoxCap560470_3,cap_relativeHlawka320Band1BoxCap560470_2,cap_relativeHlawka320Band1BoxCap560470_1,cap_relativeHlawka320Band1BoxCap560471_4,cap_relativeHlawka320Band1BoxCap560470_6,cap_relativeHlawka320Band1BoxCap560470_5,cap_relativeHlawka320Band1BoxCap560470_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560472_0 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3593647196647787605459404225919903725680982305183199277769793512179281616189736629108873018391811290457772027742627262009838938350506482628981753745932178304506570511204064978944625322224430228245757432736136268849273474785851879415618954538254465 (-3524396787325801607229561/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_1 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3593708875781291457385446407316757224611433313386324691731201515967862439824290286290892612757627214117489896500527783301925156374672620708304664245151566359558514537231525983462475804807816508022414965493126923665273941813035209081748376213221634 (-88111431973772180614179/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_2 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3592732324230051094357164277528599645662597045474304455706872096388648308054213205637329523926336656826395033460746609659514325823414362387179070436937891819649432357424196105167582125761352645948287450121783189966946052042030552240464122490876162 (-3523499545939604435573973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_3 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3591352435946415315439757609054335579060534844959968513783086367824644678962595605635582498687488309727555933771787126389086435987179239446234953418405020955321420984502485359695379179239513964577869930963578443948982601099845533925626177594814724 (-880536569766489399945579/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_4 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3591371528347116382942559954705176861964234121069354978851004581941007172422639097466316204455619230008918660758907135928080668097858366351961208374447789753844987679419974808173372736573376500217183823532515641087092286973764182017011008935526529 (-1761082507343084684618187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_5 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3593612788651436789487831698275505457766267030520721560195923175266625804720025331287222929073691892844971596635156723390433539274426010815208230961471481019377041680126690209203188955471624588093846603780143736150741603289069969608273984815329538 (-704872609551137300233983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_6 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3588378553603213639235350083068605284863679850801643873025926057127229046072609810615199276877063174540402190447947024103679083464361546938698977473661663466230898022414255665337674890460632824668118761161580783132018998369057464006946978651664642 (-439903708689745675153341/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_7 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3591306358924807347304340975531134113216593942211751523949558467820830167674233802018376532312820175373702191429595151789875286479581149644862193328509091545386396863498307675070056701916263224038607555440192524506615550836236754666886535377023236 (-880525261401559707922971/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_8 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3590498904052075406349361590995122223071061588565902795577158799951872529039921297974071473994463368482653412680341085412040462535558800360463188504886418825820150258823952650184165055626549995305748996355186936198885083892415970123967474617266305 (-88032728531735775551679/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_9 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3593678947857137508306042341994162434154117528524324335380888995541082555029218054320773001109244292184614497888278071043331358907123900877577396722671503183571161576204586918223043231631384662403757178263889526312710828303148404355052770894426242 (-3524427926038902418073973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_10 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3590957121668884778738102267294289529657360635473604541474278527322104693474645334380647585676041622491260142293430101574947794574181038700597962431010808368748896877987363619489119524988835920538575808856288664745893885525557528080612164447244418 (-3521758580518553255289129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_11 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3589467315334832955673914751992230247910993049049496550734191269628083083589907709135499914267269310583747790088587928685248974144754288731317158400401140709019787253453048871303395540447282824841523159084376576772334746282325423995295465850359937 (-704059488089529528943983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_12 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3593284258705960018712209912403909658784688754802874704176915026584806841373274371314891092019386855635668689433312088473242804981213651165310155230391539004458150648844657427512357846798121373392407029795777358288053535057748832253615738774208642 (-704808168089324024803983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560472_13 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3590857544250225222290332728341581556927473503080538881230847294561836449619023436273691711581278772118023385643163070730616454559296947326327125393767992669005486661887214777080172906306649417169579901790824498933061600286246963223262924548526210 (-1760830455401739496268913/425750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560472 : ChartTree 76 8 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560472_0)
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560472_1)
            (.leaf leaf_relativeHlawka320Band1BoxCap560472_2)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560472_3))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560472_4)
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560472_5)
            (.leaf leaf_relativeHlawka320Band1BoxCap560472_6)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560472_7)))
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560472_8)
          (.leaf leaf_relativeHlawka320Band1BoxCap560472_9))
        (.leaf leaf_relativeHlawka320Band1BoxCap560472_10))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560472_11)
          (.leaf leaf_relativeHlawka320Band1BoxCap560472_12))
        (.leaf leaf_relativeHlawka320Band1BoxCap560472_13)))

private def supportIndex_relativeHlawka320Band1BoxCap560472 {n : ℕ} (start : ℕ) (h : start+n≤76)
    (j : Fin n) : Fin 76 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560472_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560472.support (supportIndex_relativeHlawka320Band1BoxCap560472 0 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560472_through76 : ∀ j : Fin 12, ((model_relativeHlawka320Band1BoxCap560472.support (supportIndex_relativeHlawka320Band1BoxCap560472 64 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560472 : ∀ j, ((model_relativeHlawka320Band1BoxCap560472.support j).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560472 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560472_through64 a
    rwa [hEq] at hValid
  by_cases ht76 : j.val<76
  · let a : Fin 12 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560472 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560472_through76 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560472_0_valid : leaf_relativeHlawka320Band1BoxCap560472_0.Valid model_relativeHlawka320Band1BoxCap560472 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560472_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_1_valid : leaf_relativeHlawka320Band1BoxCap560472_1.Valid model_relativeHlawka320Band1BoxCap560472 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560472_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_2_valid : leaf_relativeHlawka320Band1BoxCap560472_2.Valid model_relativeHlawka320Band1BoxCap560472 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560472_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_3_valid : leaf_relativeHlawka320Band1BoxCap560472_3.Valid model_relativeHlawka320Band1BoxCap560472 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560472_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_4_valid : leaf_relativeHlawka320Band1BoxCap560472_4.Valid model_relativeHlawka320Band1BoxCap560472 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560472_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_5_valid : leaf_relativeHlawka320Band1BoxCap560472_5.Valid model_relativeHlawka320Band1BoxCap560472 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560472_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_6_valid : leaf_relativeHlawka320Band1BoxCap560472_6.Valid model_relativeHlawka320Band1BoxCap560472 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560472_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_7_valid : leaf_relativeHlawka320Band1BoxCap560472_7.Valid model_relativeHlawka320Band1BoxCap560472 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560472_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_8_valid : leaf_relativeHlawka320Band1BoxCap560472_8.Valid model_relativeHlawka320Band1BoxCap560472 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560472_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_9_valid : leaf_relativeHlawka320Band1BoxCap560472_9.Valid model_relativeHlawka320Band1BoxCap560472 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560472_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_10_valid : leaf_relativeHlawka320Band1BoxCap560472_10.Valid model_relativeHlawka320Band1BoxCap560472 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560472_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_11_valid : leaf_relativeHlawka320Band1BoxCap560472_11.Valid model_relativeHlawka320Band1BoxCap560472 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560472_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_12_valid : leaf_relativeHlawka320Band1BoxCap560472_12.Valid model_relativeHlawka320Band1BoxCap560472 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560472_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560472_13_valid : leaf_relativeHlawka320Band1BoxCap560472_13.Valid model_relativeHlawka320Band1BoxCap560472 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560472) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560472_13 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560472 : tree_relativeHlawka320Band1BoxCap560472.Valid model_relativeHlawka320Band1BoxCap560472 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560472_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560472_1_valid,leaf_relativeHlawka320Band1BoxCap560472_2_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560472_3_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560472_4_valid,⟨leaf_relativeHlawka320Band1BoxCap560472_5_valid,leaf_relativeHlawka320Band1BoxCap560472_6_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560472_7_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560472_8_valid,leaf_relativeHlawka320Band1BoxCap560472_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560472_10_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560472_11_valid,leaf_relativeHlawka320Band1BoxCap560472_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560472_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560472 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560472.orders model_relativeHlawka320Band1BoxCap560472.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560472,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560472.orders model_relativeHlawka320Band1BoxCap560472.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560472.orders model_relativeHlawka320Band1BoxCap560472.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560472.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560470_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560471_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560470_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560472.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560472.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560472,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560472.signs i (model_relativeHlawka320Band1BoxCap560472.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560472 p (131/40 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n64,support_relativeHlawka320Band1BoxCap560472,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560472 valid_relativeHlawka320Band1BoxCap560472
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(263/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560470 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560471 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560472 p ha hb X h he ht

#print axioms solution
