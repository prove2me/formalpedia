-- Prove2me | solution 1 for Hlawka320.b0r66
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:06:10.062379+00:00
-- url     : https://prove2.me/submissions/4f25ee75-d877-42a3-b176-8196b4738f40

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

def gridExponentsRelative129d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113435876920, 10113435876923), (10227267658717, 10227267658720), (10341493665761, 10341493665764),
  (10456112238340, 10456112238343), (10571121736270, 10571121736273), (10686520538523, 10686520538526), (10802307042862, 10802307042865),
  (10918479665483, 10918479665486), (11035036840667, 11035036840670), (11151977020449, 11151977020452), (11269298674285, 11269298674288),
  (11387000288730, 11387000288733), (11505080367132, 11505080367135), (11623537429321, 11623537429324), (11742370011319, 11742370011322),
  (11861576665044, 11861576665047), (11981155958034, 11981155958037), (12101106473168, 12101106473171), (12221426808400, 12221426808403),
  (12342115576493, 12342115576496), (12463171404769, 12463171404772), (12584592934857, 12584592934860), (12706378822446, 12706378822449),
  (12828527737053, 12828527737056), (12951038361787, 12951038361790), (13073909393121, 13073909393124), (13197139540674, 13197139540677),
  (13320727526993, 13320727526996), (13444672087339, 13444672087342), (13568971969483, 13568971969486), (13693625933503, 13693625933506),
  (13818632751585, 13818632751588), (13943991207833, 13943991207836), (14069700098074, 14069700098077), (14195758229680, 14195758229683),
  (14322164421383, 14322164421386), (14448917503099, 14448917503102), (14576016315754, 14576016315757), (14703459711117, 14703459711120),
  (14831246551631, 14831246551634), (14959375710254, 14959375710257), (15087846070298, 15087846070301), (15216656525273, 15216656525276),
  (15345805978736, 15345805978739), (15475293344143, 15475293344146), (15605117544699, 15605117544702), (15735277513218, 15735277513221),
  (15865772191983, 15865772191986), (15996600532606, 15996600532609), (16127761495897, 16127761495900), (16259254051727, 16259254051730),
  (16391077178904, 16391077178907), (16523229865044, 16523229865047), (16655711106445, 16655711106448), (16788519907969, 16788519907972),
  (16921655282918, 16921655282921), (17055116252920, 17055116252923), (17188901847814, 17188901847817), (17323011105537, 17323011105540),
  (17457443072011, 17457443072014), (17592196801037, 17592196801040), (17727271354189, 17727271354192), (17862665800708, 17862665800711),
  (17998379217400, 17998379217403), (18134410688535, 18134410688538), (18270759305749, 18270759305752), (18407424167947, 18407424167950),
  (18544404381207, 18544404381210), (18681699058688, 18681699058691), (18819307320536, 18819307320539), (18957228293795, 18957228293798),
  (19095461112321, 19095461112324), (19234004916690, 19234004916693), (19372858854117, 19372858854120), (19512022078369, 19512022078372),
  (19651493749685, 19651493749688), (19791273034695, 19791273034698), (19931359106336, 19931359106339), (20071751143780, 20071751143783),
  (20212448332355, 20212448332358), (20353449863465, 20353449863468), (20494754934524, 20494754934527), (20636362748874, 20636362748877),
  (20778272515721, 20778272515724), (20920483450060, 20920483450063), (21062994772605, 21062994772608), (21205805709726, 21205805709729),
  (21348915493376, 21348915493379), (21492323361025, 21492323361028), (21636028555603, 21636028555606), (21780030325425, 21780030325428),
  (21924327924136, 21924327924139), (22068920610647, 22068920610650), (22213807649073, 22213807649076), (22358988308675, 22358988308678),
  (22504461863799, 22504461863802), (22650227593820, 22650227593823), (22796284783084, 22796284783087), (22942632720852, 22942632720855),
  (23089270701245, 23089270701248), (23236198023188, 23236198023191), (23383413990359, 23383413990362), (23530917911134, 23530917911137),
  (23678709098538, 23678709098541), (23826786870188, 23826786870191), (23975150548250, 23975150548253), (24123799459386, 24123799459389),
  (24272732934702, 24272732934705), (24421950309705, 24421950309708), (24571450924255, 24571450924258), (24721234122514, 24721234122517),
  (24871299252905, 24871299252908), (25021645668063, 25021645668066), (25172272724793, 25172272724796), (25323179784026, 25323179784029),
  (25474366210772, 25474366210775), (25625831374083, 25625831374086), (25777574647005, 25777574647008), (25929595406541, 25929595406544),
  (26081893033608, 26081893033611), (26234466912999, 26234466913002), (26387316433338, 26387316433341), (26540440987047, 26540440987050),
  (26693839970305, 26693839970308), (26847512783007, 26847512783010), (27001458828732, 27001458828735), (27155677514701, 27155677514704),
  (27310168251745, 27310168251748)
]

def supportGridRelative129d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative129d40n128[i.val]!⟩

theorem supportGridValidRelative129d40n128 : supportGridRelative129d40n128.Valid (129/89:ℚ) (129/89:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (257/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (301014465373/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1669212445429/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1551014465373/1250000000000 : ℝ) ^ (257/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1551014465373/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(257/80:ℚ)) ⟨1551014465373, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14077328168413/10000000000000 : ℝ) ^ (257/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14077328168413/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(257/80:ℚ)) ⟨14077328168413, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (257/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(15001057/12850000:ℚ),(36942423/16062500:ℚ),(709413/1000000:ℚ),(301014465373/1250000000000:ℚ),(1669212445429/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0Box0660_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1443333/100000000:ℚ),(1443333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0660_0_valid : cap_relativeHlawka320Band0Box0660_0.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0660_0) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0660_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(1443333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0660_1_valid : cap_relativeHlawka320Band0Box0660_1.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0660_1) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0660_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4985864887353/5000000000000:ℚ),(1287071/50000000:ℚ),(1442093/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0660_2_valid : cap_relativeHlawka320Band0Box0660_2.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0660_2) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0660_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9971729770257/10000000000000:ℚ),(1287071/50000000:ℚ),(156127/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0660_3_valid : cap_relativeHlawka320Band0Box0660_3.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0660_3) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0660_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4971755694333/5000000000000:ℚ),(2571933/100000000:ℚ),(2571933/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0660_4_valid : cap_relativeHlawka320Band0Box0660_4.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0660_4) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box0660 : ChartReplay 128 71 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative129d40n128 (by decide) (129/89:ℚ) 72083133529190681486047876643750158039521669869481598429865211720134074960591871924636700517296364931870592045503869608305195701392979743046483142549318932360349430351630345341850381279224295078474919023611692210108894453559809697014751557228602142186807903322747062487849620734960226452188819496460933123497064705867808158037516067148852560931712711220145401583738201343788649298676111159636165022140017316395748411763086276773072279632103350006753235478352811932206932838023476527744816217359467010297283450480098701508450332327790487078240273837895797008124608311113767013011696262655209848775432987273780163510472144483447640651490586159133063919166259171986976908685222344487711389705577882342456857041975929492928914030462019070822346181273655219114490269015169916640755689061449675379855572509400641118679400903562725809147604943774567428274206371308815303924865909783982238739860050436663737701613284674472498541930199964420616123961404627428692332113797464373630641207393116574579265196695077063676384688592184873230331552104631599253960443236114192923593120427200855745479363370167367453317798911062604619446436525002906669853807878555743912522929651461031068040784271666858473757866971998914958419458970195925211670754195359768266353694836736030874133945680987623087299880333714120628909831599503109556308896670302943573302063658105917244736413874262210044922643375055155424180968634779827890908941830872945934141370601969155024145583303776288370970256457026418052020984383155278087232050980913656031936062494158380307656097354309089165482605599596480515748554509287364757818171531395883892252243489188640466555654532479262238708839278222140075488072201207842131607166011229609305550423944954024154377240470447856303431587891823682287908794902303831539272601246774117441322583294658330059230753901749511242277417275424209086852 j.val
  caps := ![cap_relativeHlawka320Band0Box0660_0,cap_relativeHlawka320Band0Box0660_1,cap_relativeHlawka320Band0Box0660_2,cap_relativeHlawka320Band0Box0660_3,cap_relativeHlawka320Band0Box0660_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box0660_0 : ReplayLeaf 71 5 := (decodeReplayLeaf 16 3468367838215693565190547425179898523278015609189071478142210391093688086421827922459238196404842136842196527868934807874067212173876774530558092883742404528572024168917025509284993789324445023297563229300574889730597292793329461792786040941572352 (-513325669439872866108147/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0660_1 : ReplayLeaf 71 5 := (decodeReplayLeaf 16 3476445252105460740265132221023920317062051222106521988469671562348442951093004328059283762809387351292602953176991552624963900895056398033200860565113407142895380408084988186266701737431564365303007392617840062138784844068284017026828541564154112 (-257260576786893997464891/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0660_2 : ReplayLeaf 71 5 := (decodeReplayLeaf 16 3475109252901197365520102210370594747758295581191807378265571209144637151676380842968225168240633803655008377444158259193215411412575843905861313748595123550310386076070535787076121634416296369068602684262447976435891712604837174079781781571932289 (-64290425388641752523679/16062500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0660_3 : ReplayLeaf 71 5 := (decodeReplayLeaf 16 3476107345264687603559959307098003800819360054866258737658923504691411053920239812309394150389606520089667991186315409044567427513529680874708559528329426328467361279242801717125709401971986510765831695494253020036487917102113922907933195341787394 (-257235564544034290014891/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0660_4 : ReplayLeaf 71 5 := (decodeReplayLeaf 16 3475790145734361554818787944300800862628755004209831701763288016584968905979738496128454998788432877826882064265578835076083608428060050115793793901031176180070371402312246241545778364849552622703763286551127428581109204854113346937114765288534145 (-514424183220975754372383/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0660_5 : ReplayLeaf 71 5 := (decodeReplayLeaf 16 3474174376440162665427945203457846524703691589475343749221603081786723293914727985577329168606363612429670565708673281394260117554643320186126167399678994613549556134408030390525008190369328307480708109426848091183758011638549258506048875900039425 (-514185057534082089866727/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0660_6 : ReplayLeaf 71 5 := (decodeReplayLeaf 16 3476112320228581456627831384413925233272845711141262811286777136845627417551379375376149243481957551784572060293040194595539832070395717313798823471897331254233427189152177165879507790171593807214764347718024388075193691294745274794234680747618561 (-257235935360197924619049/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0660_7 : ReplayLeaf 71 5 := (decodeReplayLeaf 16 3476051135986773094536440817222884223662820585036153037589932792517863689486760156796515419296387066259998875946126297520221511520311973496406118447945415594125293378240902541880791651616339741553265588257636783235034728127317645123903367441674498 (-25723140072871632842367/6425000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0660_8 : ReplayLeaf 71 5 := (decodeReplayLeaf 16 3474482173028261467341713359461980616074143158016398109281492679716974484478765465190493766458846918797782247931175540595358845906791338719112495919616435747763677403950673407607626375208333243764314082921405919903970805014429537085603226380267778 (-514230603621887719633779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0660_9 : ReplayLeaf 71 5 := (decodeReplayLeaf 16 3476203380300680229918925656392115264164522535270542083964764253189566997842218081538273694154307083467655768930547960627096964256513223386952442847200435264994178835415383994219683075151939896232566591657151008879976257149354018582567792501453058 (-257242675890939484010109/64250000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box0660 : ChartTree 71 5 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band0Box0660_0)
      (.leaf leaf_relativeHlawka320Band0Box0660_1))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band0Box0660_2)
        (.leaf leaf_relativeHlawka320Band0Box0660_3))
      (.split 0 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0Box0660_4)
            (.leaf leaf_relativeHlawka320Band0Box0660_5))
          (.leaf leaf_relativeHlawka320Band0Box0660_6))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0Box0660_7)
            (.leaf leaf_relativeHlawka320Band0Box0660_8))
          (.leaf leaf_relativeHlawka320Band0Box0660_9))))

private def supportIndex_relativeHlawka320Band0Box0660 {n : ℕ} (start : ℕ) (h : start+n≤71)
    (j : Fin n) : Fin 71 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0Box0660_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box0660.support (supportIndex_relativeHlawka320Band0Box0660 0 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box0660_through71 : ∀ j : Fin 7, ((model_relativeHlawka320Band0Box0660.support (supportIndex_relativeHlawka320Band0Box0660 64 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box0660 : ∀ j, ((model_relativeHlawka320Band0Box0660.support j).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box0660 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box0660_through64 a
    rwa [hEq] at hValid
  by_cases ht71 : j.val<71
  · let a : Fin 7 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box0660 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box0660_through71 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0Box0660_0_valid : leaf_relativeHlawka320Band0Box0660_0.Valid model_relativeHlawka320Band0Box0660 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0660) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0Box0660_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0660_1_valid : leaf_relativeHlawka320Band0Box0660_1.Valid model_relativeHlawka320Band0Box0660 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0660) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0Box0660_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0660_2_valid : leaf_relativeHlawka320Band0Box0660_2.Valid model_relativeHlawka320Band0Box0660 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0Box0660_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0660_3_valid : leaf_relativeHlawka320Band0Box0660_3.Valid model_relativeHlawka320Band0Box0660 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0Box0660_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0660_4_valid : leaf_relativeHlawka320Band0Box0660_4.Valid model_relativeHlawka320Band0Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0Box0660_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0660_5_valid : leaf_relativeHlawka320Band0Box0660_5.Valid model_relativeHlawka320Band0Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0Box0660_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0660_6_valid : leaf_relativeHlawka320Band0Box0660_6.Valid model_relativeHlawka320Band0Box0660 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0660) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0Box0660_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0660_7_valid : leaf_relativeHlawka320Band0Box0660_7.Valid model_relativeHlawka320Band0Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0Box0660_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0660_8_valid : leaf_relativeHlawka320Band0Box0660_8.Valid model_relativeHlawka320Band0Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0Box0660_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0660_9_valid : leaf_relativeHlawka320Band0Box0660_9.Valid model_relativeHlawka320Band0Box0660 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0660) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0Box0660_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box0660 : tree_relativeHlawka320Band0Box0660.Valid model_relativeHlawka320Band0Box0660 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band0Box0660_0_valid,leaf_relativeHlawka320Band0Box0660_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0Box0660_2_valid,leaf_relativeHlawka320Band0Box0660_3_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0Box0660_4_valid,leaf_relativeHlawka320Band0Box0660_5_valid⟩,leaf_relativeHlawka320Band0Box0660_6_valid⟩,⟨⟨leaf_relativeHlawka320Band0Box0660_7_valid,leaf_relativeHlawka320Band0Box0660_8_valid⟩,leaf_relativeHlawka320Band0Box0660_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box0660 (p : ℝ) (hpa : (257/80 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box0660.orders model_relativeHlawka320Band0Box0660.signs := by
    simpa only [model_relativeHlawka320Band0Box0660,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box0660.orders model_relativeHlawka320Band0Box0660.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box0660.orders model_relativeHlawka320Band0Box0660.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box0660.caps j).Valid (257/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box0660_0_valid
    · exact cap_relativeHlawka320Band0Box0660_1_valid
    · exact cap_relativeHlawka320Band0Box0660_2_valid
    · exact cap_relativeHlawka320Band0Box0660_3_valid
    · exact cap_relativeHlawka320Band0Box0660_4_valid
  have hExtra : model_relativeHlawka320Band0Box0660.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box0660.extra.bound := by
    simp only [model_relativeHlawka320Band0Box0660,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box0660.signs i (model_relativeHlawka320Band0Box0660.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box0660 p (257/80 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridRelative129d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative129d40n128,support_relativeHlawka320Band0Box0660,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box0660 valid_relativeHlawka320Band0Box0660
private def cap_relativeHlawka320Band0Box0661_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(1443333/100000000:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0661_0_valid : cap_relativeHlawka320Band0Box0661_0.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0661_0) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0661_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0661_1_valid : cap_relativeHlawka320Band0Box0661_1.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0661_1) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0661_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9971729770257/10000000000000:ℚ),(156127/50000000:ℚ),(1287071/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0661_2_valid : cap_relativeHlawka320Band0Box0661_2.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0661_2) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0661_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985864887353/5000000000000:ℚ),(1442093/100000000:ℚ),(1287071/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0661_5_valid : cap_relativeHlawka320Band0Box0661_5.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0661_5) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box0661 : ChartReplay 128 59 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative129d40n128 (by decide) (129/89:ℚ) 666556234609507139647104418337108717364348527190693064229371069805537179069003247190012792177832657972515523957019907344199259391735908583561300547115139516574006638816842707465530362553704802424218430992886239184635304012786532379446608823670319198786140137130519495226515050582102063528972416256047499664408847890373436428240949261077571356559070701115683172807776518585362254058364733132669741051022550060547168706662829522074503073882010667981743499097297215961135974096760965238372805198228820538214971788702192427103798023819374517727513594411339333169546768826676542756672032484080231994262935217059932097390487890079833408998165640551587263498063051200431456157658306476030888038215745774920352267223099021914165065466767902053491798712673208568394470201188372430179097947292477398633734236416503006853145757995747344831029288092917562292604307610521632907048595501537898922369989007357103172903874287445761457597903024682193720785836262522366802272520022430069178465186798618794125448279104382325694302984886516245676074586305521376341119949673377384809464561495589716046480121944746545247971658152418720028242310673629890770560428083228395192332273051978038393857364277006934588782683557544175313458814177757114673860663402093695909820958252085666734704607614318598343248779765638838461033261912741264313469740027338879453655522673523080912821035631717807336489824130862788708114743399780566524757856947605280479411463257577885682538056123471772919419897428707787463381834267719218124804152295333945355075955965538889 j.val
  caps := ![cap_relativeHlawka320Band0Box0661_0,cap_relativeHlawka320Band0Box0661_1,cap_relativeHlawka320Band0Box0661_2,cap_relativeHlawka320Band0Box0660_3,cap_relativeHlawka320Band0Box0660_1,cap_relativeHlawka320Band0Box0661_5,cap_relativeHlawka320Band0Box0660_0,cap_relativeHlawka320Band0Box0660_4,cap_relativeHlawka320Band0Box0660_2]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box0661_0 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3474828883731840255031105794257392586627454742804841382726390269873782588235581804015079608828505783835848097743774795185627174590332357717015880999166831651250756940851343990847436057615762896262561800777038310256267992251047714162421343674036480 (-5142819215010041541/1285000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_1 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3474828388840144064289915533893075430069941845458044034962823605678066461996156338278609806592395859109813476579976818427776206620821422567134174601186838358179822378256743862930321993893909331620994451982643577440206524093364922205985600963211520 (-128570458671644789522151/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_2 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3474411429562637818620618107451703759136590920529122330312723669201670699950901588269238556763843034295066483776579362638609284175862978151886967397386678647539991504748531390223341824051621145287391718186877439180945470246190294973366209058828544 (-514220140620597143193429/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_3 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3472832256207025814060406604904003875353146161348087825169611524782974125579453760702419097278563695048511728530219142216992586736025272167729891601672620694598313249281864876190648215787362196071583756419865933191025924490277748228620554118721666 (-513986410209341868774957/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_4 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3476661259307382212870543421527616055773490067536874074208645409238971459776364579162885583563140858790841492299664714520018097358575836437874964156226722751946588847964111793149443369133871982684765471871604226036389945793953128403533525598990598 (-257276556475042494339891/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_5 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3476394799199380047937365658578158228563492574310361029044061474314834450373120768399042775941087962651594398735654695687124034154422080277899690614088651193928349992161058205594218271317856844917514101615891839254838581618905934375209373375525124 (-514513690049448326943429/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_6 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3475428431998308978405210893748763977900414352785528841522016428850448418116642404218926086842445026279381587950120695155153075978818942496407810826105423884565030173178471685826755261643042231204701708443499047213005276582024757340882041286816004 (-257185322960842179355951/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_7 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3473314228625252450246037139267243997916618728899672279340610988098254760851584174358365889549436129052743798967157868669046534391258558216151261147244491830884920024058816705845575038017482128700827299837565669126692051607241164501611556446531844 (-257028870722146296725253/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_8 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3475403765554293458778743166010058342520869705692142912377860133681405220148322952639410391020121930808707603596411597637897949040898104243482926365390182630303206546286358675944060759030496273764420032169952192274249309769247974171842334567166080 (-514366998242617359734607/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_9 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3473980092379010814992486245917844195000886565132574323295804174441292539985158609318398966067852297389491302896780883583667411210996947515046244900922483663584196297892690556899061464437903979635539184008314587413586811274882658136426991676158212 (-257078144913487803635523/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_10 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3475568460301399834606727962068956400521521565294191011639643357856730289941977868294128982621304245589059690869656171493010844713015940035229613829712202039010406472968156352822185967844852205168172476984619856161133284957954790110485283452088580 (-514391373428634537034607/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0661_11 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 3473982254274315560936455786525009722117432225551001261776500871638882747417482352875148100384648360224101483798629845965622161705198696967103507549990763289461660640021958527428809601790311280249091469294188712377550990203354185921873541124784256 (-10283132366531371287/2570000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box0661 : ChartTree 59 9 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0Box0661_0)
            (.leaf leaf_relativeHlawka320Band0Box0661_1))
          (.leaf leaf_relativeHlawka320Band0Box0661_2))
        (.leaf leaf_relativeHlawka320Band0Box0661_3))
      (.leaf leaf_relativeHlawka320Band0Box0661_4))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0Box0661_5)
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0Box0661_6)
            (.leaf leaf_relativeHlawka320Band0Box0661_7)))
        (.leaf leaf_relativeHlawka320Band0Box0661_8))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0Box0661_9)
          (.leaf leaf_relativeHlawka320Band0Box0661_10))
        (.leaf leaf_relativeHlawka320Band0Box0661_11)))

private theorem support_relativeHlawka320Band0Box0661 : ∀ j, ((model_relativeHlawka320Band0Box0661.support j).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band0Box0661_0_valid : leaf_relativeHlawka320Band0Box0661_0.Valid model_relativeHlawka320Band0Box0661 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka320Band0Box0661_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_1_valid : leaf_relativeHlawka320Band0Box0661_1.Valid model_relativeHlawka320Band0Box0661 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0Box0661_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_2_valid : leaf_relativeHlawka320Band0Box0661_2.Valid model_relativeHlawka320Band0Box0661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0Box0661_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_3_valid : leaf_relativeHlawka320Band0Box0661_3.Valid model_relativeHlawka320Band0Box0661 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band0Box0661_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_4_valid : leaf_relativeHlawka320Band0Box0661_4.Valid model_relativeHlawka320Band0Box0661 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0Box0661_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_5_valid : leaf_relativeHlawka320Band0Box0661_5.Valid model_relativeHlawka320Band0Box0661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0Box0661_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_6_valid : leaf_relativeHlawka320Band0Box0661_6.Valid model_relativeHlawka320Band0Box0661 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band0Box0661_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_7_valid : leaf_relativeHlawka320Band0Box0661_7.Valid model_relativeHlawka320Band0Box0661 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band0Box0661_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_8_valid : leaf_relativeHlawka320Band0Box0661_8.Valid model_relativeHlawka320Band0Box0661 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0Box0661_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_9_valid : leaf_relativeHlawka320Band0Box0661_9.Valid model_relativeHlawka320Band0Box0661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0Box0661_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_10_valid : leaf_relativeHlawka320Band0Box0661_10.Valid model_relativeHlawka320Band0Box0661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0Box0661_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0661_11_valid : leaf_relativeHlawka320Band0Box0661_11.Valid model_relativeHlawka320Band0Box0661 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0661) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box0661_11 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box0661 : tree_relativeHlawka320Band0Box0661.Valid model_relativeHlawka320Band0Box0661 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0Box0661_0_valid,leaf_relativeHlawka320Band0Box0661_1_valid⟩,leaf_relativeHlawka320Band0Box0661_2_valid⟩,leaf_relativeHlawka320Band0Box0661_3_valid⟩,leaf_relativeHlawka320Band0Box0661_4_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0Box0661_5_valid,⟨leaf_relativeHlawka320Band0Box0661_6_valid,leaf_relativeHlawka320Band0Box0661_7_valid⟩⟩,leaf_relativeHlawka320Band0Box0661_8_valid⟩,⟨⟨leaf_relativeHlawka320Band0Box0661_9_valid,leaf_relativeHlawka320Band0Box0661_10_valid⟩,leaf_relativeHlawka320Band0Box0661_11_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box0661 (p : ℝ) (hpa : (257/80 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box0661.orders model_relativeHlawka320Band0Box0661.signs := by
    simpa only [model_relativeHlawka320Band0Box0661,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box0661.orders model_relativeHlawka320Band0Box0661.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box0661.orders model_relativeHlawka320Band0Box0661.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box0661.caps j).Valid (257/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box0661_0_valid
    · exact cap_relativeHlawka320Band0Box0661_1_valid
    · exact cap_relativeHlawka320Band0Box0661_2_valid
    · exact cap_relativeHlawka320Band0Box0660_3_valid
    · exact cap_relativeHlawka320Band0Box0660_1_valid
    · exact cap_relativeHlawka320Band0Box0661_5_valid
    · exact cap_relativeHlawka320Band0Box0660_0_valid
    · exact cap_relativeHlawka320Band0Box0660_4_valid
    · exact cap_relativeHlawka320Band0Box0660_2_valid
  have hExtra : model_relativeHlawka320Band0Box0661.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box0661.extra.bound := by
    simp only [model_relativeHlawka320Band0Box0661,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box0661.signs i (model_relativeHlawka320Band0Box0661.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box0661 p (257/80 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridRelative129d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative129d40n128,support_relativeHlawka320Band0Box0661,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box0661 valid_relativeHlawka320Band0Box0661
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (257/80 : ℝ)≤p) (hb : p≤(129/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0Box0660 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0Box0661 p ha hb X h he ht

#print axioms solution
