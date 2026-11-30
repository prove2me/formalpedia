-- Prove2me | solution 1 for Hlawka330.b1r6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:27:05.26382+00:00
-- url     : https://prove2.me/submissions/5fce7fdf-f733-4e12-9dcd-95c7f3aaf05b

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
private def cap_relativeHlawka330Band1Box0060_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0060_0_valid : cap_relativeHlawka330Band1Box0060_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0060_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0060_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0060_1_valid : cap_relativeHlawka330Band1Box0060_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0060_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0060_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0060_2_valid : cap_relativeHlawka330Band1Box0060_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0060_2) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0060_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0060_3_valid : cap_relativeHlawka330Band1Box0060_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0060_3) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0060_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954061506579/10000000000000:ℚ),(32229/1562500:ℚ),(32229/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0060_4_valid : cap_relativeHlawka330Band1Box0060_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0060_4) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0060 : ChartReplay 64 83 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n64 (by decide) (269/189:ℚ) 1530256946314487223659612263004281052501520649609427271015408699799688949082262002371656633652075734360613171984245050539722593864095521116937633660645339931413815887167726610414128089635981263562504582976880657132901227097214434297673936391848410593861228997633386345368238569237135489743745228138619703179652979933542658013016888869703774665350010559322646757813197812403506786500464128162776990547545640104160273881773480139828244586251687252771405222207702707590853905483858612166432490015278262564847498728045688126280530064808788513983421263309344211865608205024364375395673738306287649565416929370452320123915923199988652752864682449429480187584228305019842272751872678473473133303308976240662118445853706755752034335393318889326488483113481759460421497548538878598399082325407299186277846374343241843839581542303477801059389744964406058623024817700810843466061931280599237929249882643422923174487981369009364019090897610987947492503900891746089334873880001713727832993553919797545730560030666983601602471897045118136008962015293617549163193793575260431243610481835628913021542619708862765896144302620168890462563956819335563624165923574140474249967454382614777084872020443444308302458466877599159261414880977430725222753328944466770007275637056492252487620822830233108402075242379763457000368829263070622578845047101046186861581633853146597532629279799483479039063993868808485133588380043027161486656020788388813613381638469243013387673145230924177848930077774886516077036531599529779737414785018427331579176786089042458207816488708348182953628691018190207674558059931526734697339519031294428770855653752645235634087909607453242249404950631357390885722697393972245489527477502782575633863934290136772914631830635645188804195278963663266708141437134657660799772006205342980396275257450090791977922362094876247687884915882950753561719990607145465408615797725036282788341050507816300104907726466675230947483336192877361678568683369577755637885569722516830426267114670769662671818054211091754613430047431853846764985429576322245013191481366307429569090706659660834969096081066797553336243093762809274008274446561739882131485816149481607375262051 j.val
  caps := ![cap_relativeHlawka330Band1Box0060_0,cap_relativeHlawka330Band1Box0060_1,cap_relativeHlawka330Band1Box0060_2,cap_relativeHlawka330Band1Box0060_3,cap_relativeHlawka330Band1Box0060_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0060_0 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3726479826569520336759755142256023501264085068452526875805296047601356620083074828065634911400474064217652705861076546469134613993777753727751639823316147933544615794910699902321296001405042705357969698899400361356858012484045735272208484314644736 (-10730092953209169/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0060_1 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3735526394682016014564689540019797404019865486415059803760335587501036830589592864589724047409821048240654531680304117897518754179867627577960222904911055701300977480897727024077869910868421904736439500323929176639117380065507366400215654397493377 (-268903543325662653/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0060_2 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3736447440222488557821145351276101202115864095370617408099949625420960320582753979315868970232976399164955853750912206849322136082782204820366807153976803964648145457097966110989569637264515675059569240012314795931536895183527287198343535201353986 (-1075879383779841987/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0060_3 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3737011408380694927769961026747428523302795463959314592199634607927869936249313803798990888573942597138652287719803629536945279064018732059481108326477211089142798801999360334160988070808548571539990975438159915649830844604839733203560932619845888 (-538020881692353999/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0060_4 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3736683138904532633225128117389781721122170270220143315598712798215489972799509525775397609799212857192243942297103787281150672644270575968395714231482159857668268414844193948356340425246510638250368940339081037163539753341438670984509540237377665 (-537973617676997013/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0060_5 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3735722528075295384166473381525366879891698184837228167999682386368753922558868199879099008689473761125932139149130770255492837748433485785248580648107338046710417548459618776725741524115722774897691791960444995676910673619651149461727028230017153 (-1075670660870849193/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0060_6 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3737400679770145596624475958012552709615191335948963380012161813914431265278256829053542696275670837011256122776097726639502727273851877134930357076492119125695762957378918902116651045942425424075451994267692429780141206968474322424329922883690625 (-215230768812916533/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0060_7 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3737053396034076539733563977950981441179086594246960876471503804810274291121315668588650689029535513398981132224245893620745417898866757290108065781390043537933190643344205813379322825268518143149342415600726020356884665594996385846366444274057474 (-1076053859387283831/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0060_8 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3736121879627189648121503256292109362368109208808677050507278901951829021337361614229589559930981861099650892983978309039449182670028600041949662882490105168789496219384530314331585272355308461529528148841965397019818278302218571004583004116353282 (-268946415156742479/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0060_9 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3735980965728432341889682727234123100928024509224976294666186356173895631680332327502503097352820159980711042909663428822494430363785053394258504244063220685333132603653329149872112346122992837171247628240242882771103035197840797325336914118050050 (-33617032798866363/7812500000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0060_10 : ReplayLeaf 83 5 := (decodeReplayLeaf 16 3735663088977889857458395073193274835742257667125745592427912693834168031838433376045501278937504550030919507405561628988041492115034018891860765864835885310840577242940065309826196870318412381362643599579304776796795684761180417388874738581373186 (-268913383439503791/62500000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0060 : ChartTree 83 5 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band1Box0060_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0060_1)
        (.leaf leaf_relativeHlawka330Band1Box0060_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band1Box0060_3)
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0060_4)
            (.leaf leaf_relativeHlawka330Band1Box0060_5))
          (.leaf leaf_relativeHlawka330Band1Box0060_6))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0060_7)
            (.leaf leaf_relativeHlawka330Band1Box0060_8))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0060_9)
            (.leaf leaf_relativeHlawka330Band1Box0060_10)))))

private def supportIndex_relativeHlawka330Band1Box0060 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0060_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0060.support (supportIndex_relativeHlawka330Band1Box0060 0 (by decide) j)).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0060_through83 : ∀ j : Fin 19, ((model_relativeHlawka330Band1Box0060.support (supportIndex_relativeHlawka330Band1Box0060 64 (by decide) j)).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0060 : ∀ j, ((model_relativeHlawka330Band1Box0060.support j).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0060 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0060_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0060 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0060_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0060_0_valid : leaf_relativeHlawka330Band1Box0060_0.Valid model_relativeHlawka330Band1Box0060 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0060_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0060_1_valid : leaf_relativeHlawka330Band1Box0060_1.Valid model_relativeHlawka330Band1Box0060 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0060_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0060_2_valid : leaf_relativeHlawka330Band1Box0060_2.Valid model_relativeHlawka330Band1Box0060 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0060_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0060_3_valid : leaf_relativeHlawka330Band1Box0060_3.Valid model_relativeHlawka330Band1Box0060 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0060_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0060_4_valid : leaf_relativeHlawka330Band1Box0060_4.Valid model_relativeHlawka330Band1Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0060_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0060_5_valid : leaf_relativeHlawka330Band1Box0060_5.Valid model_relativeHlawka330Band1Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0060_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0060_6_valid : leaf_relativeHlawka330Band1Box0060_6.Valid model_relativeHlawka330Band1Box0060 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0060_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0060_7_valid : leaf_relativeHlawka330Band1Box0060_7.Valid model_relativeHlawka330Band1Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0060_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0060_8_valid : leaf_relativeHlawka330Band1Box0060_8.Valid model_relativeHlawka330Band1Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0060_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0060_9_valid : leaf_relativeHlawka330Band1Box0060_9.Valid model_relativeHlawka330Band1Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0060_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0060_10_valid : leaf_relativeHlawka330Band1Box0060_10.Valid model_relativeHlawka330Band1Box0060 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0060) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0060_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0060 : tree_relativeHlawka330Band1Box0060.Valid model_relativeHlawka330Band1Box0060 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0060_0_valid,⟨leaf_relativeHlawka330Band1Box0060_1_valid,leaf_relativeHlawka330Band1Box0060_2_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0060_3_valid,⟨⟨⟨leaf_relativeHlawka330Band1Box0060_4_valid,leaf_relativeHlawka330Band1Box0060_5_valid⟩,leaf_relativeHlawka330Band1Box0060_6_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0060_7_valid,leaf_relativeHlawka330Band1Box0060_8_valid⟩,⟨leaf_relativeHlawka330Band1Box0060_9_valid,leaf_relativeHlawka330Band1Box0060_10_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0060 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0060.orders model_relativeHlawka330Band1Box0060.signs := by
    simpa only [model_relativeHlawka330Band1Box0060,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0060.orders model_relativeHlawka330Band1Box0060.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0060.orders model_relativeHlawka330Band1Box0060.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0060.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0060_0_valid
    · exact cap_relativeHlawka330Band1Box0060_1_valid
    · exact cap_relativeHlawka330Band1Box0060_2_valid
    · exact cap_relativeHlawka330Band1Box0060_3_valid
    · exact cap_relativeHlawka330Band1Box0060_4_valid
  have hExtra : model_relativeHlawka330Band1Box0060.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0060.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0060,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0060.signs i (model_relativeHlawka330Band1Box0060.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0060 p (67/20 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n64,support_relativeHlawka330Band1Box0060,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0060 valid_relativeHlawka330Band1Box0060
private def cap_relativeHlawka330Band1Box0061_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0061_3_valid : cap_relativeHlawka330Band1Box0061_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0061_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0061_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0061_6_valid : cap_relativeHlawka330Band1Box0061_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0061_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0061 : ChartReplay 64 42 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n64 (by decide) (269/189:ℚ) 11186629074052220671192903484610751288528479729298377925654812511231775729968026373143679913979997413429109419120388397539688060933588830195168078488129168271459186427883070370889780839770260192751520014434554324001112173319030156623262384841096010399053253331641043804943046306051662256983869956651681293957264343863458924186885976221061575748179161854386807673287076147281546591907642388022939306471259115541990967237714811443608127503468750616336490424579959617902968947596924983087067655352600287838026364162713229933155928949841235389482011714862588865858184951504338411975937946755009468802621255829967187480529689776405630036315405973281429316449304238389064451787872173260655618660416955515596787235091976251511602761878462360039729288135285699456245912896572249141355453640722272687117080405342348651043080658188278546873052032213617596933241447970778349032571997949823111179712468457941661767628419988907666946135048238800749870356372952055891663526103639304257712468537969806899396302509808180096364160873801910610131020348021493776023358186223260539704978554303159642444179346 j.val
  caps := ![cap_relativeHlawka330Band1Box0060_0,cap_relativeHlawka330Band1Box0060_1,cap_relativeHlawka330Band1Box0060_2,cap_relativeHlawka330Band1Box0061_3,cap_relativeHlawka330Band1Box0060_3,cap_relativeHlawka330Band1Box0060_4,cap_relativeHlawka330Band1Box0061_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0061_0 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3737362911719647039702761520834442337078840133748023535756119469429617365030015362290441918701776463265916401017900072933115480854015849671646955412238889538181379066740320786753393348177634838293597581163558032096054835496271369826784155124891904 (-21522859484563863/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0061_1 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3735627196306450955184279359822582401042259425951420163650054137300688628354506855656667336971902790552576951398308500182145672818557839339551129492800728660418673169313349527866310818394485857978663438912238738851562746576710373184414647006527744 (-1075643182772794587/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0061_2 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3735766677623982009803347792385808014335283104430550594212387144278726337988660416717294895722982352852733237381520768308439144658094799054096782391840435391887594423677906153192179746852889006559685608383270318598811738128565149552450121067135233 (-10756833607492557/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0061_3 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3736300222966338288192275609457907563122777864362904671964828112168853761118766045691065937768606956410252616999149901358255778990915333128226774674866750044272554105337250304469586829944028833518873907849404084350670292905767265625341876194771201 (-5379184925444463/1250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0061_4 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3732645916634737193130960202569699069423837564303674924516441407175073778702177861307320285537636516056771562381791522880570727803297206942782805526484468097935277044803825507057225781612055985335361234493856010653140405115992199682173629666041984 (-1074784768548433261/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0061_5 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3736904850384425874782757267173146121223309898565811266345719146180135388906721224969939029149204742333570182919204877731748867541734586585610540991994289815292871392238523678697309447166652411778538699443872929381871161493676388694590957996736771 (-1076011095970986797/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0061_6 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3732382998909403877864136943021191080381133833927928285517587436231599941008804770577718421894801231713296254242513601372257048633990656469399370242885979903283676971085412564336791680830789547118351480093290792864966775927708815484572161340293250 (-537354526414864157/125000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0061 : ChartTree 42 7 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band1Box0061_0)
      (.leaf leaf_relativeHlawka330Band1Box0061_1))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0061_2)
          (.leaf leaf_relativeHlawka330Band1Box0061_3))
        (.leaf leaf_relativeHlawka330Band1Box0061_4))
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0061_5)
        (.leaf leaf_relativeHlawka330Band1Box0061_6)))

private theorem support_relativeHlawka330Band1Box0061 : ∀ j, ((model_relativeHlawka330Band1Box0061.support j).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0061_0_valid : leaf_relativeHlawka330Band1Box0061_0.Valid model_relativeHlawka330Band1Box0061 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0061) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0061_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0061_1_valid : leaf_relativeHlawka330Band1Box0061_1.Valid model_relativeHlawka330Band1Box0061 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0061) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0061_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0061_2_valid : leaf_relativeHlawka330Band1Box0061_2.Valid model_relativeHlawka330Band1Box0061 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0061) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0061_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0061_3_valid : leaf_relativeHlawka330Band1Box0061_3.Valid model_relativeHlawka330Band1Box0061 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0061) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0061_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0061_4_valid : leaf_relativeHlawka330Band1Box0061_4.Valid model_relativeHlawka330Band1Box0061 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0061) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0061_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0061_5_valid : leaf_relativeHlawka330Band1Box0061_5.Valid model_relativeHlawka330Band1Box0061 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0061) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0061_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0061_6_valid : leaf_relativeHlawka330Band1Box0061_6.Valid model_relativeHlawka330Band1Box0061 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0061) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0061_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0061 : tree_relativeHlawka330Band1Box0061.Valid model_relativeHlawka330Band1Box0061 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0061_0_valid,leaf_relativeHlawka330Band1Box0061_1_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0061_2_valid,leaf_relativeHlawka330Band1Box0061_3_valid⟩,leaf_relativeHlawka330Band1Box0061_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0061_5_valid,leaf_relativeHlawka330Band1Box0061_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0061 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0061.orders model_relativeHlawka330Band1Box0061.signs := by
    simpa only [model_relativeHlawka330Band1Box0061,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0061.orders model_relativeHlawka330Band1Box0061.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0061.orders model_relativeHlawka330Band1Box0061.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0061.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0060_0_valid
    · exact cap_relativeHlawka330Band1Box0060_1_valid
    · exact cap_relativeHlawka330Band1Box0060_2_valid
    · exact cap_relativeHlawka330Band1Box0061_3_valid
    · exact cap_relativeHlawka330Band1Box0060_3_valid
    · exact cap_relativeHlawka330Band1Box0060_4_valid
    · exact cap_relativeHlawka330Band1Box0061_6_valid
  have hExtra : model_relativeHlawka330Band1Box0061.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0061.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0061,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0061.signs i (model_relativeHlawka330Band1Box0061.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0061 p (67/20 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n64,support_relativeHlawka330Band1Box0061,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0061 valid_relativeHlawka330Band1Box0061
private def cap_relativeHlawka330Band1Box0062_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0062_5_valid : cap_relativeHlawka330Band1Box0062_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0062_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0062_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(112521/50000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0062_6_valid : cap_relativeHlawka330Band1Box0062_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0062_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0062_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2494253676893/2500000000000:ℚ),(1032007/50000000:ℚ),(22077/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0062_7_valid : cap_relativeHlawka330Band1Box0062_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0062_7) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(37004799/400000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(37004799/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0062_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(3989902111/4000000000:ℚ),(2063881/100000000:ℚ),(405929/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0062_8_valid : cap_relativeHlawka330Band1Box0062_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0062_8) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(37004799/400000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(37004799/400000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0062_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4993283984879/5000000000000:ℚ),(1299753/100000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0062_9_valid : cap_relativeHlawka330Band1Box0062_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0062_9) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9172638333/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9172638333/2500000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0062_10 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4978954091129/5000000000000:ℚ),(113131/4000000:ℚ),(224613/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0062_10_valid : cap_relativeHlawka330Band1Box0062_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0062_10) (p:=(67/20:ℚ)) (caps:=![⟨(9172638333/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9172638333/2500000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0062 : ChartReplay 64 102 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n64 (by decide) (269/189:ℚ) 1200477647007374045242945889655976774598749234370060702123666153802567842545142553322137328935429769517406214933737800637038603267565000043906088230298023010706641749729891032343897384007884590221689537107712158740659562754141321235121202843057871868111933498415169807619026258918873015967422328467684240077058624167495373956031288951769137645355679615642564717909150957183542745743124200205323392597498883936770764524160565422353552251482345787693890885704860400021288568289964145634475783136042448843873961904669732653529837000001652104324433918513051863334271089987034768727349776264337125316584604906199868142232918383045972729617423078463930806261405271333341218192759140104635060315335800651231544162158396059196960798139079505988591954489526697728730405510236383134313843466952877880407398669458761768798553779314444883586588682022782060379941679505300680713923906769186431891281940657016799237216324341530570907583735926974345883667936086219148448546382415130815743509807164916840949860031361513220756105262963579148455800434673607406974234291271856413383465482670308367952346078890755275063590922848882447791194347594000052370902797906738219366690041295775199500075851726262021464454039821922567672441302849785700571454361494345287768123087458207660288536929031379392592723430997003659989827116088575420106014620993911850099836124299191462969567424396411582177035368339137685394387290855723497065263907823162403066345405585240697934589764544457440007183201243654453745384927269956164828603340345488760145007268433234136978785548379237953985620117259202708665371871159069264446253632754160168010062506326108752393526526252368379156062572832290576870477059163621984053641512993019208116347825717528727315339939562645645086124928293443515663356281513955798730960965934978655275158435129160449232473628063150222228241190793507816622455445422916053145444724233129836894841962735436517346814929742609063218256477368899367694012152690887183973812548558350891877410978861379290277744567927108791824965625407583362209544157204295510143154323792460247359366485864933646270628722844918879314649615154370330205828793265326630887616026405905632796769451704351514203895430358132489306730826871866905979844081267864375684936625092524707038020364336345120159543416104715331139731480663460920228020240094752527057581951272789155303013346318744106919412368508573242104269048903890916796735550568912260435757120121858231770648976316829642599688801001157296170020214860333578815874452092637158422751240873120845306001348919888284835567275974032331052022006477371626507597334448073843104274426165337445417905488397926579708324611130724373332664399557643 j.val
  caps := ![cap_relativeHlawka330Band1Box0060_1,cap_relativeHlawka330Band1Box0061_3,cap_relativeHlawka330Band1Box0060_0,cap_relativeHlawka330Band1Box0061_6,cap_relativeHlawka330Band1Box0060_3,cap_relativeHlawka330Band1Box0062_5,cap_relativeHlawka330Band1Box0062_6,cap_relativeHlawka330Band1Box0062_7,cap_relativeHlawka330Band1Box0062_8,cap_relativeHlawka330Band1Box0062_9,cap_relativeHlawka330Band1Box0062_10,cap_relativeHlawka330Band1Box0060_4,cap_relativeHlawka330Band1Box0060_2]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0062_0 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3737028104463708171871618768173612326633180826176348910114744469931521667572482459256765730633148220235442620448178571054480260252276048492574017182160980110283879682487396968333513218030105226045308435399849442681267644460209021427634729244921985 (-538023289053595437/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_1 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3735156398021785456543020215667654794177292263754442874520351429703601210098801952305621960529358329500912465315692312757753431431792107732179371012363507144943318211014031695123652930707517611340774943477664270618037311063500764437312150510792833 (-537753817616444163/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_2 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3736920530637115360550574035393394462885301836015608194222471988708770764769107150193187958076251056931276917177213262641055730516491499996875861516251786219761913578135471969304506827169585845045666130684533263541031028685522681129798597266112772 (-1076015602200883959/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_3 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3731289861293313030603273414924271046774404309026824079717832236047102999750852643015708345898716254158769044204810076746971013568258330692112932750546641231801726624635144344125611419438211116119202296228502361419878773750193230133781372915417348 (-268598574269845953/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_4 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3737336995022925057893224666129733490276300728948950857036794321210073880167920193370793949639398015971096889583034094270982354934827826011689237164055825945422950821919183484361807165761671664669832311632043204917307422685223893735952311244132483 (-1076135511100952307/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_5 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3737314203957968948020763886843537340989549646601299338106452444003900469659830989962572646393767537421625407327964410581102762216342995489648695002934363274735633389741076298905912825690736608632978665201989801446025109230769474116152566179430664 (-538064484360483483/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_6 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3736179834049507012765955777123795507198770685988175750757914231722220755230192214079220520395794593633211462453413599316279341872397152347512265336021097960240010524164789373544883363587600809071630731395714487474652506075134360075319494784319752 (-537901161105382833/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_7 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3732167304270658342156028134171289639211050805409835573578753897734824935538786755678143651101055850222375327116525136890398850835485566849387811307224421520738778905073404683293733984231886916936327090962664922193369887324266713210281485916438788 (-537323469862578741/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_8 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3736177281450231634141307212682981099138280020291456837269948452489150709845273801651325926094301560274418826007452245844234837935050791035983104182926018175558135306324141774229695701389509677274389239539357523600770053150289734091303984622043266 (-268950394412458641/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_9 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3736751460005537718017526696221431649607580000633979937861834447772374645001672371910837315427273867202986702882135968622586443261271532780678875019267468765596615203528203233106443588639941612009141153587100894697193544210739766351324975642341506 (-21519338339806149/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_10 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3737323815275647849564495439287767397224786332490383809111216931782090673873890147771156877753941511688082668895308799683066086902319088404581788427303702096010306570671719266724891742886128358395487796435265351600370178473185950040487242630693132 (-1076131735074802749/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_11 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3735530171487066037862452233720065211145657608411364395293243840202730529695202060177285401495736838269876210544311333104790924302089438370158689441933081858398062916997939895265587487067182139410556882553644196515948093454537959483216691248759044 (-1075615248801397707/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_12 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3736321373074617222306000280146457038287533391289858170886394727747154837115370026955103863622428931432842243459341431593420544917637371827625222885748647041065114536212793093584244723615301317016882372160425495813472447141987639262688519983202564 (-1075843076856621063/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_13 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3736841868904352312519448093893271982378506348357348921584639652423581466021226894458227353917689900964854463281374378078704852578046791103120657609778189979770656597962365785874876314885004998775679843141923016613852404921306509307177384247156866 (-43039718578306983/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0062_14 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3736206688435758395487780599603228708707361298485432240032912624720644257059931992956902091247938689938501457428266439919881701445806065587613546529914959752599612373608150661180453056789725147494401132609149780588053615057426067350176008243773708 (-1075810043662211733/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0062 : ChartTree 102 13 :=
  .split 0 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band1Box0062_0)
      (.leaf leaf_relativeHlawka330Band1Box0062_1))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band1Box0062_2)
              (.leaf leaf_relativeHlawka330Band1Box0062_3))
            (.split 2 true
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band1Box0062_4)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0062_5)
                  (.leaf leaf_relativeHlawka330Band1Box0062_6)))
              (.leaf leaf_relativeHlawka330Band1Box0062_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0062_8)
            (.leaf leaf_relativeHlawka330Band1Box0062_9)))
        (.leaf leaf_relativeHlawka330Band1Box0062_10))
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0062_11)
            (.leaf leaf_relativeHlawka330Band1Box0062_12))
          (.leaf leaf_relativeHlawka330Band1Box0062_13))
        (.leaf leaf_relativeHlawka330Band1Box0062_14)))

private def supportIndex_relativeHlawka330Band1Box0062 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0062_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0062.support (supportIndex_relativeHlawka330Band1Box0062 0 (by decide) j)).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0062_through102 : ∀ j : Fin 38, ((model_relativeHlawka330Band1Box0062.support (supportIndex_relativeHlawka330Band1Box0062 64 (by decide) j)).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0062 : ∀ j, ((model_relativeHlawka330Band1Box0062.support j).witness).Valid supportGridRelative269d80n64 (269/189:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0062 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0062_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0062 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0062_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0062_0_valid : leaf_relativeHlawka330Band1Box0062_0.Valid model_relativeHlawka330Band1Box0062 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0062_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_1_valid : leaf_relativeHlawka330Band1Box0062_1.Valid model_relativeHlawka330Band1Box0062 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0062_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_2_valid : leaf_relativeHlawka330Band1Box0062_2.Valid model_relativeHlawka330Band1Box0062 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0062_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_3_valid : leaf_relativeHlawka330Band1Box0062_3.Valid model_relativeHlawka330Band1Box0062 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0062_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_4_valid : leaf_relativeHlawka330Band1Box0062_4.Valid model_relativeHlawka330Band1Box0062 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0062_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_5_valid : leaf_relativeHlawka330Band1Box0062_5.Valid model_relativeHlawka330Band1Box0062 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0062_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_6_valid : leaf_relativeHlawka330Band1Box0062_6.Valid model_relativeHlawka330Band1Box0062 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0062_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_7_valid : leaf_relativeHlawka330Band1Box0062_7.Valid model_relativeHlawka330Band1Box0062 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0062_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_8_valid : leaf_relativeHlawka330Band1Box0062_8.Valid model_relativeHlawka330Band1Box0062 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0062_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_9_valid : leaf_relativeHlawka330Band1Box0062_9.Valid model_relativeHlawka330Band1Box0062 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0062_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_10_valid : leaf_relativeHlawka330Band1Box0062_10.Valid model_relativeHlawka330Band1Box0062 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0062_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_11_valid : leaf_relativeHlawka330Band1Box0062_11.Valid model_relativeHlawka330Band1Box0062 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0062_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_12_valid : leaf_relativeHlawka330Band1Box0062_12.Valid model_relativeHlawka330Band1Box0062 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0062_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_13_valid : leaf_relativeHlawka330Band1Box0062_13.Valid model_relativeHlawka330Band1Box0062 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0062_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0062_14_valid : leaf_relativeHlawka330Band1Box0062_14.Valid model_relativeHlawka330Band1Box0062 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0062) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0062_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0062 : tree_relativeHlawka330Band1Box0062.Valid model_relativeHlawka330Band1Box0062 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0062_0_valid,leaf_relativeHlawka330Band1Box0062_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0062_2_valid,leaf_relativeHlawka330Band1Box0062_3_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0062_4_valid,⟨leaf_relativeHlawka330Band1Box0062_5_valid,leaf_relativeHlawka330Band1Box0062_6_valid⟩⟩,leaf_relativeHlawka330Band1Box0062_7_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0062_8_valid,leaf_relativeHlawka330Band1Box0062_9_valid⟩⟩,leaf_relativeHlawka330Band1Box0062_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0062_11_valid,leaf_relativeHlawka330Band1Box0062_12_valid⟩,leaf_relativeHlawka330Band1Box0062_13_valid⟩,leaf_relativeHlawka330Band1Box0062_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0062 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0062.orders model_relativeHlawka330Band1Box0062.signs := by
    simpa only [model_relativeHlawka330Band1Box0062,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0062.orders model_relativeHlawka330Band1Box0062.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0062.orders model_relativeHlawka330Band1Box0062.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0062.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0060_1_valid
    · exact cap_relativeHlawka330Band1Box0061_3_valid
    · exact cap_relativeHlawka330Band1Box0060_0_valid
    · exact cap_relativeHlawka330Band1Box0061_6_valid
    · exact cap_relativeHlawka330Band1Box0060_3_valid
    · exact cap_relativeHlawka330Band1Box0062_5_valid
    · exact cap_relativeHlawka330Band1Box0062_6_valid
    · exact cap_relativeHlawka330Band1Box0062_7_valid
    · exact cap_relativeHlawka330Band1Box0062_8_valid
    · exact cap_relativeHlawka330Band1Box0062_9_valid
    · exact cap_relativeHlawka330Band1Box0062_10_valid
    · exact cap_relativeHlawka330Band1Box0060_4_valid
    · exact cap_relativeHlawka330Band1Box0060_2_valid
  have hExtra : model_relativeHlawka330Band1Box0062.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0062.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0062,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0062.signs i (model_relativeHlawka330Band1Box0062.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0062 p (67/20 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n64,support_relativeHlawka330Band1Box0062,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0062 valid_relativeHlawka330Band1Box0062
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(269/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0060 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0061 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0062 p ha hb X h he ht

#print axioms solution
