-- Prove2me | solution 1 for Hlawka330.b0r87
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:53:57.835403+00:00
-- url     : https://prove2.me/submissions/e1aa57de-eb1b-4b68-9978-7ac2a9c6c47a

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

def gridExponentsRelative67d20n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111554527227, 10111554527230), (10223477649556, 10223477649559), (10335767735467, 10335767735470),
  (10448423173084, 10448423173087), (10561442369790, 10561442369793), (10674823751849, 10674823751852), (10788565764050, 10788565764053),
  (10902666869347, 10902666869350), (11017125548516, 11017125548519), (11131940299822, 11131940299825), (11247109638690, 11247109638693),
  (11362632097386, 11362632097389), (11478506224710, 11478506224713), (11594730585690, 11594730585693), (11711303761289, 11711303761292),
  (11828224348120, 11828224348123), (11945490958160, 11945490958163), (12063102218483, 12063102218486), (12181056770988, 12181056770991),
  (12299353272145, 12299353272148), (12417990392736, 12417990392739), (12536966817608, 12536966817611), (12656281245433, 12656281245436),
  (12775932388473, 12775932388476), (12895918972347, 12895918972350), (13016239735805, 13016239735808), (13136893430512, 13136893430515),
  (13257878820831, 13257878820834), (13379194683611, 13379194683614), (13500839807988, 13500839807991), (13622812995178, 13622812995181),
  (13745113058283, 13745113058286), (13867738822104, 13867738822107), (13990689122948, 13990689122951), (14113962808445, 14113962808448),
  (14237558737375, 14237558737378), (14361475779485, 14361475779488), (14485712815324, 14485712815327), (14610268736070, 14610268736073),
  (14735142443371, 14735142443374), (14860332849180, 14860332849183), (14985838875600, 14985838875603), (15111659454730, 15111659454733),
  (15237793528514, 15237793528517), (15364240048593, 15364240048596), (15490997976162, 15490997976165), (15618066281827, 15618066281830),
  (15745443945467, 15745443945470), (15873129956097, 15873129956100), (16001123311737, 16001123311740), (16129423019281, 16129423019284),
  (16258028094367, 16258028094370), (16386937561256, 16386937561259), (16516150452704, 16516150452707), (16645665809848, 16645665809851),
  (16775482682082, 16775482682085), (16905600126943, 16905600126946), (17036017210001, 17036017210004), (17166733004743, 17166733004746),
  (17297746592466, 17297746592469), (17429057062172, 17429057062175), (17560663510457, 17560663510460), (17692565041416, 17692565041419),
  (17824760766533, 17824760766536), (17957249804591, 17957249804594), (18090031281565, 18090031281568), (18223104330536, 18223104330539),
  (18356468091590, 18356468091593), (18490121711728, 18490121711731), (18624064344776, 18624064344779), (18758295151297, 18758295151300),
  (18892813298502, 18892813298505), (19027617960165, 19027617960168), (19162708316539, 19162708316542), (19298083554274, 19298083554277),
  (19433742866335, 19433742866338), (19569685451919, 19569685451922), (19705910516385, 19705910516388), (19842417271169, 19842417271172),
  (19979204933711, 19979204933714), (20116272727381, 20116272727384), (20253619881407, 20253619881410), (20391245630800, 20391245630803),
  (20529149216286, 20529149216289), (20667329884236, 20667329884239), (20805786886596, 20805786886599), (20944519480822, 20944519480825),
  (21083526929815, 21083526929818), (21222808501851, 21222808501854), (21362363470522, 21362363470525), (21502191114672, 21502191114675),
  (21642290718334, 21642290718337), (21782661570669, 21782661570672), (21923302965910, 21923302965913), (22064214203298, 22064214203301),
  (22205394587026, 22205394587029), (22346843426185, 22346843426188), (22488560034703, 22488560034706), (22630543731293, 22630543731296),
  (22772793839397, 22772793839400), (22915309687136, 22915309687139), (23058090607252, 23058090607255), (23201135937060, 23201135937063),
  (23344445018396, 23344445018399), (23488017197568, 23488017197571), (23631851825303, 23631851825306), (23775948256702, 23775948256705),
  (23920305851190, 23920305851193), (24064923972471, 24064923972474), (24209801988478, 24209801988481), (24354939271331, 24354939271334),
  (24500335197289, 24500335197292), (24645989146705, 24645989146708), (24791900503988, 24791900503991), (24938068657551, 24938068657554),
  (25084492999777, 25084492999780), (25231172926971, 25231172926974), (25378107839321, 25378107839324), (25525297140858, 25525297140861),
  (25672740239415, 25672740239418), (25820436546589, 25820436546592), (25968385477698, 25968385477701), (26116586451748, 26116586451751),
  (26265038891391, 26265038891394), (26413742222891, 26413742222894), (26562695876083, 26562695876086), (26711899284341, 26711899284344),
  (26861351884541, 26861351884544)
]

def supportGridRelative67d20n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative67d20n128[i.val]!⟩

theorem supportGridValidRelative67d20n128 : supportGridRelative67d20n128.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (267/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (461649685477/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1589923483957/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2461649685477/2000000000000 : ℝ) ^ (267/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2461649685477/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(267/80:ℚ)) ⟨2461649685477, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6949085955671/5000000000000 : ℝ) ^ (267/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6949085955671/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(267/80:ℚ)) ⟨6949085955671, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (267/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118694827/97900000:ℚ),(430460037/195800000:ℚ),(22401/31250:ℚ),(461649685477/2000000000000:ℚ),(1589923483957/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0870_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0870_0_valid : cap_relativeHlawka330Band0Box0870_0.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0870_0) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0870_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(14499/6250000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0870_1_valid : cap_relativeHlawka330Band0Box0870_1.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0870_1) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0870_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1052917/50000000:ℚ),(1168121/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0870_2_valid : cap_relativeHlawka330Band0Box0870_2.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0870_2) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0870_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(1052917/50000000:ℚ),(231827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0870_3_valid : cap_relativeHlawka330Band0Box0870_3.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0870_3) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0870_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9953187271427/10000000000000:ℚ),(420883/20000000:ℚ),(420883/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0870_4_valid : cap_relativeHlawka330Band0Box0870_4.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0870_4) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0870 : ChartReplay 128 100 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative67d20n128 (by decide) (67/47:ℚ) 423901446974317443541023571927912621271345751259272874257541067978407881174322917245368464871180939609375179515252784519092148749011815866747913846710301855357972007695390104969111784620904737295457387145886181908691436175313715583754767969765717154305687559770920739028271024937639773044534240828931909855606861140509665347824552632345182424248564908932985636889485546652766590180908368761703028942502840597604956624301863216206489116076882825799857668501973511789162560486414229487816056544602324067505138145925376648678568235120280878352638726294549768634588963864219037255452937786884146683132682717399156954225624689333706814386414493687122491663992817455250875749970292142431270898344554803829714895007081322588487110690436677221955401297727735303235860729726003964407129065205722352248332016988597140612850379513560292313608896221917793745501972473425680090536973637666503508575854010945644121052510797514010668992282705068929130559215641088981218325697597202384701743247024990857969415449664077877606795763076984137700574783472030100614558789512559190370809129184475664208548359065606446166474128204433391580167789694220829272864505386815495460960414807484808012418430397873150939795975829070161050096459637357319869788851585703680650759709997360476433737824722310972324395178490453864038481788360172530248170722053325091431094665047011566163340894282691926361915608708682512020589911499909117834621697394873514279664160498287750627907908334277477693918316924890066275617636773481881417118485021387867362185563329632133744782306213473542839651459122722285069156482439353571258459407020800749954948822502727095848540146515122477254275219544233849044949208792596495721377079012383912961356456836204341973305078847781632479503547868800898463492053443823753184214173938154640095192672234688946280947467402306911107091931061072555802926328131079805484696510562313392331935292558307721088490427306494478869309767527339903268880140213859456033498198518622721605553670369176162221285847111633486543026328385274498965760943200567737894518056938477979333046527188798306815049092779693680402073331625762188762087074846792005361874106150976453874912673361715550408698487745854365637392503406252780964544336205672553674646917748645791472039022801362351296187679217563686119669319205050805299559664953694816601338420466822821403333658527838072929682449511018810365773977754958643480658226499605710966564569915754389956161265435330347597712683730662729487591514096763904018303991648996279762236987837553938629091132267426933320179456273323273483498475248401257513216876069383568455325007595231664 j.val
  caps := ![cap_relativeHlawka330Band0Box0870_0,cap_relativeHlawka330Band0Box0870_1,cap_relativeHlawka330Band0Box0870_2,cap_relativeHlawka330Band0Box0870_3,cap_relativeHlawka330Band0Box0870_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0870_0 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3701006578854693337869212369180271411879337896669957040658416350630010329237437399043769409159421928674655989506677758394452759506287162182497777407741467162248818441932718155714449161990760822224134149711911092098402386302933165831201082021884034 (-521647666890472822745721/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_1 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3710744875323806385078292514263324275274342042916387321072612923630576510526664549778680080648078532986838386889196193018211847699712989060627947161967031088985713068326932860021971546626041726144476201015105053637259697889436866532150432463282432 (-1046040509351303398985799/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_2 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3709834899729168947812444533154756146641986489484173844598225922550804265792309072949618729738732110782804415940300235349771199731810530238042333783507116046054544997740524950767431919357120621500917207387957067775907529710630438290439153791062145 (-1045783991970643624127241/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_3 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3710834659096267588009803613821683574457531171993943361419402330665415258041716183940960844335206091166139277175077009872025210402023831498688670789290878231209480850379131581937061978750167218864014968974747234808047291890535718855942317435740418 (-261516452813542538238789/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_4 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3710930069005906599795903688515077536322795348025954951914343071058184348798494749230649520963182590338755561412411309581708688965343340819241348793278451345282386636402187393117283317315144117876591379734256529775219038033559897470629509036691585 (-1046092699427491494122871/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_5 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3709986727292173711448380912232311673930413465271617062101903063988612407738547677319368398197148274250645129970764723109401988132135810158324718730412075661753147916339698616384783764666428745038714042175018798727210787986852241191521595258265857 (-130728347803030585013091/30593750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_6 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3709943697761537005322049354101403428575993774568019654257339458414867772708719554984153227360659419503898878992135065866663213345782568972861132791435432308846104042598100981561634358966336144812480413360737935826767896351772192712088304836767873 (-104581464564452296739187/24475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_7 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3709611156588628046303672704346159298467665139226941942291943802111724112024076500104688542611996570815502440432389294845271274667819766794822110935230758332022352811519549243121522230052110304933662235088672471513396667608072872845143478852243585 (-1045720912373635968748299/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_8 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3709379130523909167139804913700220316692089784851396527993689426229681079418948820654007212566968203921064051374690503046982261715901195655880039534121101724044772449696508727035326257773250779008555401043270068364844054390801551310910043551129859 (-1045655539072318356019287/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_9 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3709596257743879749582642788990397300843963236073338745409252868872283903573220593695282931413000238229529978602312898738669604817634795164338875417734171754962175538221927551276496591097771123472083377195025810124861762424311671463194012016664836 (-209143341616521994523943/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_10 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3710422726876517516795717824056944853942496107722425016183665959825950084850360172478119833062743337350050663431167803042772057797939697932447527483504967164238016333368028365789278792480115819965585677586558696697300772747680104640863077619949826 (-1045949689283538158807643/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_11 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3710189398465229918269515346771919611512165001710541433580017292354985315519861503662381798154270994314041808737413019999696664138659539761496814552797326526534008923562790147390789282439447896915283080007045122801829691495512938983502805617303810 (-1045883912303432154519357/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0870_12 : ReplayLeaf 100 5 := (decodeReplayLeaf 16 3709882174909620884316875809813058501389535923176197854882210564714395389628052139239826658861824685798141063379293671610756293481271533266406165232327282857592335162251067025187725676203610757447368993399003844915434539073346150478649996514386178 (-1045797341220003034933071/244750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0870 : ChartTree 100 5 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0870_0)
      (.leaf leaf_relativeHlawka330Band0Box0870_1))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0870_2)
        (.leaf leaf_relativeHlawka330Band0Box0870_3))
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0870_4)
            (.leaf leaf_relativeHlawka330Band0Box0870_5))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0870_6)
            (.leaf leaf_relativeHlawka330Band0Box0870_7)))
        (.split 1 true
          (.split 2 true
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0870_8)
              (.leaf leaf_relativeHlawka330Band0Box0870_9))
            (.leaf leaf_relativeHlawka330Band0Box0870_10))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0870_11)
            (.leaf leaf_relativeHlawka330Band0Box0870_12)))))

private def supportIndex_relativeHlawka330Band0Box0870 {n : ℕ} (start : ℕ) (h : start+n≤100)
    (j : Fin n) : Fin 100 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0870_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0870.support (supportIndex_relativeHlawka330Band0Box0870 0 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0870_through100 : ∀ j : Fin 36, ((model_relativeHlawka330Band0Box0870.support (supportIndex_relativeHlawka330Band0Box0870 64 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0870 : ∀ j, ((model_relativeHlawka330Band0Box0870.support j).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0870 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0870_through64 a
    rwa [hEq] at hValid
  by_cases ht100 : j.val<100
  · let a : Fin 36 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0870 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0870_through100 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0870_0_valid : leaf_relativeHlawka330Band0Box0870_0.Valid model_relativeHlawka330Band0Box0870 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0870_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_1_valid : leaf_relativeHlawka330Band0Box0870_1.Valid model_relativeHlawka330Band0Box0870 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0870_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_2_valid : leaf_relativeHlawka330Band0Box0870_2.Valid model_relativeHlawka330Band0Box0870 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0870_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_3_valid : leaf_relativeHlawka330Band0Box0870_3.Valid model_relativeHlawka330Band0Box0870 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0870_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_4_valid : leaf_relativeHlawka330Band0Box0870_4.Valid model_relativeHlawka330Band0Box0870 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0870_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_5_valid : leaf_relativeHlawka330Band0Box0870_5.Valid model_relativeHlawka330Band0Box0870 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0870_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_6_valid : leaf_relativeHlawka330Band0Box0870_6.Valid model_relativeHlawka330Band0Box0870 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band0Box0870_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_7_valid : leaf_relativeHlawka330Band0Box0870_7.Valid model_relativeHlawka330Band0Box0870 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band0Box0870_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_8_valid : leaf_relativeHlawka330Band0Box0870_8.Valid model_relativeHlawka330Band0Box0870 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0870_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_9_valid : leaf_relativeHlawka330Band0Box0870_9.Valid model_relativeHlawka330Band0Box0870 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0870_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_10_valid : leaf_relativeHlawka330Band0Box0870_10.Valid model_relativeHlawka330Band0Box0870 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0870_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_11_valid : leaf_relativeHlawka330Band0Box0870_11.Valid model_relativeHlawka330Band0Box0870 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band0Box0870_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0870_12_valid : leaf_relativeHlawka330Band0Box0870_12.Valid model_relativeHlawka330Band0Box0870 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0870_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0870 : tree_relativeHlawka330Band0Box0870.Valid model_relativeHlawka330Band0Box0870 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band0Box0870_0_valid,leaf_relativeHlawka330Band0Box0870_1_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0870_2_valid,leaf_relativeHlawka330Band0Box0870_3_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0870_4_valid,leaf_relativeHlawka330Band0Box0870_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0870_6_valid,leaf_relativeHlawka330Band0Box0870_7_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0870_8_valid,leaf_relativeHlawka330Band0Box0870_9_valid⟩,leaf_relativeHlawka330Band0Box0870_10_valid⟩,⟨leaf_relativeHlawka330Band0Box0870_11_valid,leaf_relativeHlawka330Band0Box0870_12_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0870 (p : ℝ) (hpa : (267/80 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0870.orders model_relativeHlawka330Band0Box0870.signs := by
    simpa only [model_relativeHlawka330Band0Box0870,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0870.orders model_relativeHlawka330Band0Box0870.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0870.orders model_relativeHlawka330Band0Box0870.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0870.caps j).Valid (267/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0870_0_valid
    · exact cap_relativeHlawka330Band0Box0870_1_valid
    · exact cap_relativeHlawka330Band0Box0870_2_valid
    · exact cap_relativeHlawka330Band0Box0870_3_valid
    · exact cap_relativeHlawka330Band0Box0870_4_valid
  have hExtra : model_relativeHlawka330Band0Box0870.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0870.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0870,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0870.signs i (model_relativeHlawka330Band0Box0870.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0870 p (267/80 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridRelative67d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative67d20n128,support_relativeHlawka330Band0Box0870,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0870 valid_relativeHlawka330Band0Box0870
private def cap_relativeHlawka330Band0Box0871_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0871_1_valid : cap_relativeHlawka330Band0Box0871_1.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0871_1) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0871_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(231827/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0871_4_valid : cap_relativeHlawka330Band0Box0871_4.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0871_4) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0871_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1168121/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0871_6_valid : cap_relativeHlawka330Band0Box0871_6.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0871_6) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0871 : ChartReplay 128 42 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative67d20n128 (by decide) (67/47:ℚ) 11874305290629732392700121880028194553584664716079299196498123483946056124022168048995393924555561192536533154878789749168870339957588538607090678239009279918311248984652117125581673837036981519574296838228618898695164675718072027064541474177542977200478045460243152420529578168169176661224933736247505940244438878625064408256626090572390489536515051679932128646391507455106918565497386559384187388106903326838728779711644190121848576660590368774314581449416233643043428583911889343915842082144003747710404943039146163160887778670521473535601733287536850210643401305998175285663440513867757189103415651537843229169462294328167778002686914464861332817170320508455442505592345846507820356848988961031318467478776349866603549728958416346464892280231742405261725154027312423658447280200000656516612895646346688855021742919145073687908575233284018648119262375965885003326544496817159798638245622226131251492555450230475787981039396508247470938753208805089556064914158012586858192877144912021222958732229425661285517116826326538053452645852690859865076936932895643566258016699879644083536384200 j.val
  caps := ![cap_relativeHlawka330Band0Box0870_1,cap_relativeHlawka330Band0Box0871_1,cap_relativeHlawka330Band0Box0870_2,cap_relativeHlawka330Band0Box0870_0,cap_relativeHlawka330Band0Box0871_4,cap_relativeHlawka330Band0Box0870_4,cap_relativeHlawka330Band0Box0871_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0871_0 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3711103906225926645432422587820997467372028553432719298719427920716742104254763648734988417175752618667671220701315119474770035243487890520106899603870628564684561891060978471815237058142886009378444182551998151967606760646334087627060340799529216 (-523070865405510198324663/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0871_1 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3706674052512533539010997071891238591431191553489181352514768014890652428458463050375837598163631381776668702943000834958915971448426206481917193437647974764750607395682157705513189867711201543176035105073956120393141547634220189479698044935409792 (-1044892965319666691327241/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0871_2 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3710036502978038720023038854847469138461729974653729947226736424570819530221391209524727748914224262072990985909150034442256449166400075930754220715060767852593972526190889054338489698052934134802957941409889286239657722245389382492713833177768195 (-522920404608205335783221/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0871_3 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3709266060794795675116252392405016380094275008768541304890812027895940363017664290738952583207384086506510630425261618372081953883644257919598073452926053028649801406513187266273595170629181148550374718557272121085919379755777156604829929884049664 (-1045623630015403740989313/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0871_4 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3710764905414036616926689616163458075432638832574311581554770890058538918796544897383892991780003316120671044073724395809087449789864421220022467198576817842211394989431349398294780341031037525405947068977149555592109855546264837111583638086181120 (-1046046161621864837173299/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0871_5 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3709524915198834710392419799906572017613259892643493668241599791106467694238994183323383163515883085461404492624880517797482775734657047277786367327338365075824378413608794861134772416972898911413033366386780119457071776636057686382061927889731712 (-261424150674363806407539/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0871_6 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3707481924136166624935841517936338558486683983312542805074341020633896797080849483060285026371598642047057999999673239610907887075732028205049908408075909680899326865844463045837136319500505224708204879452983823937779828222746096201252475327701248 (-261280176316731960104307/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0871_7 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3709860738285096872370169471637045832519283422158210290758747082827114417351431255349907837518535178665332576711279628501288257267618215840280250305598354801266176508961331956130800263473738470678894406206577409313767515383349790063131905647403264 (-1045791270369179981573299/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0871_8 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3708874966120148703274898102646981761070285073706115887487019729462488123260549412122942922762331730529104129872644644672978590185034208377531154835994168975225347970257319829721027324537454065060549158260960121124990099448562365732334971538886784 (-1045513400428203177444357/244750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0871 : ChartTree 42 7 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0871_0)
        (.leaf leaf_relativeHlawka330Band0Box0871_1))
      (.leaf leaf_relativeHlawka330Band0Box0871_2))
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0871_3)
          (.leaf leaf_relativeHlawka330Band0Box0871_4))
        (.leaf leaf_relativeHlawka330Band0Box0871_5))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0871_6)
          (.leaf leaf_relativeHlawka330Band0Box0871_7))
        (.leaf leaf_relativeHlawka330Band0Box0871_8)))

private theorem support_relativeHlawka330Band0Box0871 : ∀ j, ((model_relativeHlawka330Band0Box0871.support j).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band0Box0871_0_valid : leaf_relativeHlawka330Band0Box0871_0.Valid model_relativeHlawka330Band0Box0871 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0871) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0871_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0871_1_valid : leaf_relativeHlawka330Band0Box0871_1.Valid model_relativeHlawka330Band0Box0871 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0871) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0871_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0871_2_valid : leaf_relativeHlawka330Band0Box0871_2.Valid model_relativeHlawka330Band0Box0871 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0871) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0871_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0871_3_valid : leaf_relativeHlawka330Band0Box0871_3.Valid model_relativeHlawka330Band0Box0871 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0871) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0871_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0871_4_valid : leaf_relativeHlawka330Band0Box0871_4.Valid model_relativeHlawka330Band0Box0871 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0871) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0871_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0871_5_valid : leaf_relativeHlawka330Band0Box0871_5.Valid model_relativeHlawka330Band0Box0871 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0871) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0871_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0871_6_valid : leaf_relativeHlawka330Band0Box0871_6.Valid model_relativeHlawka330Band0Box0871 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0871) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0871_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0871_7_valid : leaf_relativeHlawka330Band0Box0871_7.Valid model_relativeHlawka330Band0Box0871 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0871) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0871_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0871_8_valid : leaf_relativeHlawka330Band0Box0871_8.Valid model_relativeHlawka330Band0Box0871 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0871) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0871_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0871 : tree_relativeHlawka330Band0Box0871.Valid model_relativeHlawka330Band0Box0871 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band0Box0871_0_valid,leaf_relativeHlawka330Band0Box0871_1_valid⟩,leaf_relativeHlawka330Band0Box0871_2_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0871_3_valid,leaf_relativeHlawka330Band0Box0871_4_valid⟩,leaf_relativeHlawka330Band0Box0871_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0871_6_valid,leaf_relativeHlawka330Band0Box0871_7_valid⟩,leaf_relativeHlawka330Band0Box0871_8_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0871 (p : ℝ) (hpa : (267/80 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0871.orders model_relativeHlawka330Band0Box0871.signs := by
    simpa only [model_relativeHlawka330Band0Box0871,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0871.orders model_relativeHlawka330Band0Box0871.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0871.orders model_relativeHlawka330Band0Box0871.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0871.caps j).Valid (267/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0870_1_valid
    · exact cap_relativeHlawka330Band0Box0871_1_valid
    · exact cap_relativeHlawka330Band0Box0870_2_valid
    · exact cap_relativeHlawka330Band0Box0870_0_valid
    · exact cap_relativeHlawka330Band0Box0871_4_valid
    · exact cap_relativeHlawka330Band0Box0870_4_valid
    · exact cap_relativeHlawka330Band0Box0871_6_valid
  have hExtra : model_relativeHlawka330Band0Box0871.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0871.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0871,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0871.signs i (model_relativeHlawka330Band0Box0871.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0871 p (267/80 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridRelative67d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative67d20n128,support_relativeHlawka330Band0Box0871,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0871 valid_relativeHlawka330Band0Box0871
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (267/80 : ℝ)≤p) (hb : p≤(67/20 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0870 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0871 p ha hb X h he ht

#print axioms solution
