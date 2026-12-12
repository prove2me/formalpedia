-- Prove2me | solution 1 for Helfgott.g2_tail_tv_table_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T15:38:52.522244+00:00
-- url     : https://prove2.me/submissions/166daa5a-b1ee-4c95-8eef-ee0e8fb5ce0b

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore
import Theorems.hex_e8.hex_6b.Thm_Helfgott_g2_tail_Plo_table_A_book
import Theorems.hex_fa.hex_bb.Thm_Helfgott_g2_tail_Plo_table_BD_book

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

open Finset
open TernaryGoldbach.MinorArcs.G2TailNum

namespace G2TvAll

def keysA : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 119, 120, 121, 123, 125, 126, 128, 129, 131, 133, 135, 136, 138, 140, 142, 144, 147, 149, 151, 153, 156, 158, 161, 163, 166, 169, 172, 175, 178, 181, 185, 188, 192, 196, 200, 204, 208, 212, 217, 222, 227, 232, 238, 243, 250, 256, 263, 270, 277, 285, 294, 303, 312, 322, 333, 344, 357, 370, 384, 400, 416, 434, 454, 476, 500, 526, 555, 588, 625, 666, 714, 769, 833, 909, 1000, 1111, 1250, 1428, 1666, 2000, 2500]
def valsA : List ℕ := [0, 693147073758398942546725, 794513350751989166731925, 802504519430904684557103, 808702951411580525109667, 808905530919064533153571, 811645987449066550560479, 811658099139990230619654, 811668782408512971595668, 811678338917852010991920, 812458542430360189003130, 812458558736533725431771, 812458573736759222103201, 812902031931500591822497, 812904455936766393416093, 813142555178833268684088, 813366215037320568671862, 813366424810211322180289, 813366623238343369253614, 813498554577108024946158, 813624047621647760676261, 813624493756511504233085, 813704248157559356249604, 813704301593485225568519, 813704352847734093134126, 813704402091486456488217, 813757025393293976355376, 813807734690680044379283, 813856664342639988795892, 813856941307311292630742, 813887394193661787181816, 814012339482252475863159, 814133439684040700142875, 814164836391270556216893, 814165100478357962086336, 814183494945864059086261, 814201385391410359711579, 814201443327904958105116, 814217473258739828334101, 814281996223850581206538, 814344925865373551518226, 814361332094534321420294, 814361454749452290789666, 814371566787600029827380, 814381451569587276721884, 814391119085929776187784, 814391131718896112416905, 814399988193793407995329, 814408662047884086634056, 814417160660555261425545, 814425490972755523385712, 814425506782793787155733, 814425522291670042576676, 814432828350889667959382, 814440000346383079123365, 814440045809160079912455, 814440090467243712074055, 814444517981823043739956, 814463356525897039733973, 814467793374438424164339, 814472156883272167794830, 814472157228875977967899, 814476244741523014341802, 814480267881209567040963, 814484228644118291164883, 814499250960421786544468, 814503205468351727194125, 814503230159269877116469, 814503254489723730979450, 814506839097861519794382, 814506870928684467151808, 814509086627630475160201, 814511271764235497860853, 814520672016427760963001, 814522861500304763060896, 814525021983541343304651, 814527154224357002321620, 814527154823037190369696, 814529178912454438610302, 814537207148928844491508, 814545135653175795142225, 814552966872705188169476, 814555036938555927396906, 814562591928596380054328, 814570057508370565848000, 814572142538499251068645, 814572176891273400631428, 814573267894826934695978, 814574346570392644567032, 814574370567209367086123, 814574394298862435290486, 814575385535415830963643, 814576366055688289522534, 814580763147981457733137, 814590876534024665381669, 814608859325367300147446, 814626655763186966315738, 814636596079801165520930, 814646435477752296679304, 814656175985607949123616, 814665819571379426758851, 814670260355773834040060, 814671534196949403887387, 814671562710456984359078, 814671590951103815498864, 814672168514401222798971, 814672193401938803277965, 814672747487623129828130, 814673296466454176091810, 814682012028968273317409, 814684596043080488029991, 814687157087874235957249, 814693032496368642719568, 814709293190626619820646, 814715051164902341920446, 814723322500692935137605, 814724003626725885118433, 814724679100195333524027, 814725354572266304936262, 814726215269623772120447, 814726640467724225677212, 814727064844570716075149, 814727067364834834219105, 814727467760587186010978, 814728472462584931500472, 814728823073369774137337, 814729168199201047322335, 814729512341050805250344, 814731533015806481008181, 814733544457986811655685, 814733818714479562303597, 814737993208399482383530, 814743383506500374240015, 814745728075630057207397, 814746307852855500453991, 814746874835863579681976, 814747153169396364020090, 814749486793847933013566, 814753970062223194819686, 814756290578060243899964, 814757853935709824149448, 814758146590386143194538, 814758916858260317128155, 814760306092508068148364, 814760568708878946634534, 814763709198140909341538, 814764552104220173668477, 814766627795374718079367, 814773514698191776907367, 814787124536256389869429, 814798535142692262871650, 814800735206215830930218, 814800990484045683401863, 814802829506282444599026, 814817040090590767167086, 814829682765202970473732, 814836367931594513690119, 814838284369877633481956, 814838804460172652248188, 814838944055129192533670, 814839474107652813002670, 814839677121270131769719, 814839903574288052891737, 814840231109161111896435, 814842315410583624090843, 814852837678952743218944, 814858876006057100768091, 814858997491764599490629, 814860147414850741855393, 814860935934406101279024, 814864934316253873718808, 814868332039050124014032, 814869116035358964525947, 814869262063102535822158, 814870669641628027080593, 814871620711775968342585, 814872793607830624273594, 814877672509520952991541, 814880927199265743991863, 814883028646840459530129, 814884171263854139063923, 814886467974101476465455, 814895555831647186699164, 814900306334343396473753, 814903394838842171627485, 814910355140425034177963, 814910598397306509960473, 814911255162384049335592, 814911695346378365906568, 814914091300464978349431, 814916714947096073557077, 814919629940971464241051, 814922991664377548185137, 814925511599626769936967, 814927680050443500176757, 814929802657645658717868]
def keysB : List ℕ := [3333, 5000, 10000]
def valsB : List ℕ := [814935125515553732946690, 814937987166246897367623, 814940420740572327349256]

theorem hTabA : keysA.map (fun k => (walkV (k - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo) = valsA :=
  Helfgott.g2_tail_Plo_table_A_book

theorem hTabB : keysB.map (fun k => (walkV (k - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo) = valsB :=
  Helfgott.g2_tail_Plo_table_BD_book

/-- The trie entry at a symbolic key, spelled out through `Vt`. -/
theorem tvS (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ XX) :
    sV.tv.get (1, 0) j =
      (lam2 (cP + tailV - ∑ i ∈ Finset.Icc 1 (j - 1), tL i),
       cdiv (cP + tailV - ∑ i ∈ Finset.Icc 1 (j - 1), tL i)
         (lam2 (cP + tailV - ∑ i ∈ Finset.Icc 1 (j - 1), tL i))) :=
  sV_spec.2.2.2.2.1 j h1 h2

/-- `Plo` of a prefix walk, extracted once from `walkV_spec`. -/
theorem sum_form (f : ℕ) : (walkV f 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = ∑ j ∈ Finset.Icc 1 f, tL j := by
  have hv := (walkV_spec f 0 (⟨0, 0, 0, 0, .nil, []⟩ : SV) VInv_zero).2.2.1
  simpa only [Nat.zero_add] using hv

theorem sm_1 : (∑ j ∈ Finset.Icc 1 (1 - 1), tL j) = 0 := by
  rw [← sum_form (1 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[0]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_2 : (∑ j ∈ Finset.Icc 1 (2 - 1), tL j) = 693147073758398942546725 := by
  rw [← sum_form (2 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[1]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_3 : (∑ j ∈ Finset.Icc 1 (3 - 1), tL j) = 794513350751989166731925 := by
  rw [← sum_form (3 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[2]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_4 : (∑ j ∈ Finset.Icc 1 (4 - 1), tL j) = 802504519430904684557103 := by
  rw [← sum_form (4 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[3]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_5 : (∑ j ∈ Finset.Icc 1 (5 - 1), tL j) = 808702951411580525109667 := by
  rw [← sum_form (5 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[4]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_6 : (∑ j ∈ Finset.Icc 1 (6 - 1), tL j) = 808905530919064533153571 := by
  rw [← sum_form (6 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[5]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_7 : (∑ j ∈ Finset.Icc 1 (7 - 1), tL j) = 811645987449066550560479 := by
  rw [← sum_form (7 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[6]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_8 : (∑ j ∈ Finset.Icc 1 (8 - 1), tL j) = 811658099139990230619654 := by
  rw [← sum_form (8 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[7]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_9 : (∑ j ∈ Finset.Icc 1 (9 - 1), tL j) = 811668782408512971595668 := by
  rw [← sum_form (9 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[8]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_10 : (∑ j ∈ Finset.Icc 1 (10 - 1), tL j) = 811678338917852010991920 := by
  rw [← sum_form (10 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[9]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_11 : (∑ j ∈ Finset.Icc 1 (11 - 1), tL j) = 812458542430360189003130 := by
  rw [← sum_form (11 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[10]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_12 : (∑ j ∈ Finset.Icc 1 (12 - 1), tL j) = 812458558736533725431771 := by
  rw [← sum_form (12 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[11]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_13 : (∑ j ∈ Finset.Icc 1 (13 - 1), tL j) = 812458573736759222103201 := by
  rw [← sum_form (13 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[12]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_14 : (∑ j ∈ Finset.Icc 1 (14 - 1), tL j) = 812902031931500591822497 := by
  rw [← sum_form (14 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[13]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_15 : (∑ j ∈ Finset.Icc 1 (15 - 1), tL j) = 812904455936766393416093 := by
  rw [← sum_form (15 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[14]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_16 : (∑ j ∈ Finset.Icc 1 (16 - 1), tL j) = 813142555178833268684088 := by
  rw [← sum_form (16 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[15]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_17 : (∑ j ∈ Finset.Icc 1 (17 - 1), tL j) = 813366215037320568671862 := by
  rw [← sum_form (17 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[16]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_18 : (∑ j ∈ Finset.Icc 1 (18 - 1), tL j) = 813366424810211322180289 := by
  rw [← sum_form (18 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[17]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_19 : (∑ j ∈ Finset.Icc 1 (19 - 1), tL j) = 813366623238343369253614 := by
  rw [← sum_form (19 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[18]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_20 : (∑ j ∈ Finset.Icc 1 (20 - 1), tL j) = 813498554577108024946158 := by
  rw [← sum_form (20 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[19]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_21 : (∑ j ∈ Finset.Icc 1 (21 - 1), tL j) = 813624047621647760676261 := by
  rw [← sum_form (21 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[20]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_22 : (∑ j ∈ Finset.Icc 1 (22 - 1), tL j) = 813624493756511504233085 := by
  rw [← sum_form (22 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[21]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_23 : (∑ j ∈ Finset.Icc 1 (23 - 1), tL j) = 813704248157559356249604 := by
  rw [← sum_form (23 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[22]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_24 : (∑ j ∈ Finset.Icc 1 (24 - 1), tL j) = 813704301593485225568519 := by
  rw [← sum_form (24 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[23]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_25 : (∑ j ∈ Finset.Icc 1 (25 - 1), tL j) = 813704352847734093134126 := by
  rw [← sum_form (25 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[24]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_26 : (∑ j ∈ Finset.Icc 1 (26 - 1), tL j) = 813704402091486456488217 := by
  rw [← sum_form (26 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[25]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_27 : (∑ j ∈ Finset.Icc 1 (27 - 1), tL j) = 813757025393293976355376 := by
  rw [← sum_form (27 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[26]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_28 : (∑ j ∈ Finset.Icc 1 (28 - 1), tL j) = 813807734690680044379283 := by
  rw [← sum_form (28 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[27]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_29 : (∑ j ∈ Finset.Icc 1 (29 - 1), tL j) = 813856664342639988795892 := by
  rw [← sum_form (29 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[28]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_30 : (∑ j ∈ Finset.Icc 1 (30 - 1), tL j) = 813856941307311292630742 := by
  rw [← sum_form (30 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[29]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_31 : (∑ j ∈ Finset.Icc 1 (31 - 1), tL j) = 813887394193661787181816 := by
  rw [← sum_form (31 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[30]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_32 : (∑ j ∈ Finset.Icc 1 (32 - 1), tL j) = 814012339482252475863159 := by
  rw [← sum_form (32 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[31]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_33 : (∑ j ∈ Finset.Icc 1 (33 - 1), tL j) = 814133439684040700142875 := by
  rw [← sum_form (33 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[32]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_34 : (∑ j ∈ Finset.Icc 1 (34 - 1), tL j) = 814164836391270556216893 := by
  rw [← sum_form (34 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[33]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_35 : (∑ j ∈ Finset.Icc 1 (35 - 1), tL j) = 814165100478357962086336 := by
  rw [← sum_form (35 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[34]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_36 : (∑ j ∈ Finset.Icc 1 (36 - 1), tL j) = 814183494945864059086261 := by
  rw [← sum_form (36 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[35]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_37 : (∑ j ∈ Finset.Icc 1 (37 - 1), tL j) = 814201385391410359711579 := by
  rw [← sum_form (37 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[36]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_38 : (∑ j ∈ Finset.Icc 1 (38 - 1), tL j) = 814201443327904958105116 := by
  rw [← sum_form (38 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[37]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_39 : (∑ j ∈ Finset.Icc 1 (39 - 1), tL j) = 814217473258739828334101 := by
  rw [← sum_form (39 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[38]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_40 : (∑ j ∈ Finset.Icc 1 (40 - 1), tL j) = 814281996223850581206538 := by
  rw [← sum_form (40 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[39]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_41 : (∑ j ∈ Finset.Icc 1 (41 - 1), tL j) = 814344925865373551518226 := by
  rw [← sum_form (41 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[40]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_42 : (∑ j ∈ Finset.Icc 1 (42 - 1), tL j) = 814361332094534321420294 := by
  rw [← sum_form (42 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[41]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_43 : (∑ j ∈ Finset.Icc 1 (43 - 1), tL j) = 814361454749452290789666 := by
  rw [← sum_form (43 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[42]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_44 : (∑ j ∈ Finset.Icc 1 (44 - 1), tL j) = 814371566787600029827380 := by
  rw [← sum_form (44 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[43]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_45 : (∑ j ∈ Finset.Icc 1 (45 - 1), tL j) = 814381451569587276721884 := by
  rw [← sum_form (45 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[44]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_46 : (∑ j ∈ Finset.Icc 1 (46 - 1), tL j) = 814391119085929776187784 := by
  rw [← sum_form (46 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[45]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_47 : (∑ j ∈ Finset.Icc 1 (47 - 1), tL j) = 814391131718896112416905 := by
  rw [← sum_form (47 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[46]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_48 : (∑ j ∈ Finset.Icc 1 (48 - 1), tL j) = 814399988193793407995329 := by
  rw [← sum_form (48 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[47]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_49 : (∑ j ∈ Finset.Icc 1 (49 - 1), tL j) = 814408662047884086634056 := by
  rw [← sum_form (49 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[48]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_50 : (∑ j ∈ Finset.Icc 1 (50 - 1), tL j) = 814417160660555261425545 := by
  rw [← sum_form (50 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[49]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_51 : (∑ j ∈ Finset.Icc 1 (51 - 1), tL j) = 814425490972755523385712 := by
  rw [← sum_form (51 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[50]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_52 : (∑ j ∈ Finset.Icc 1 (52 - 1), tL j) = 814425506782793787155733 := by
  rw [← sum_form (52 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[51]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_53 : (∑ j ∈ Finset.Icc 1 (53 - 1), tL j) = 814425522291670042576676 := by
  rw [← sum_form (53 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[52]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_54 : (∑ j ∈ Finset.Icc 1 (54 - 1), tL j) = 814432828350889667959382 := by
  rw [← sum_form (54 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[53]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_55 : (∑ j ∈ Finset.Icc 1 (55 - 1), tL j) = 814440000346383079123365 := by
  rw [← sum_form (55 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[54]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_56 : (∑ j ∈ Finset.Icc 1 (56 - 1), tL j) = 814440045809160079912455 := by
  rw [← sum_form (56 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[55]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_57 : (∑ j ∈ Finset.Icc 1 (57 - 1), tL j) = 814440090467243712074055 := by
  rw [← sum_form (57 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[56]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_58 : (∑ j ∈ Finset.Icc 1 (58 - 1), tL j) = 814444517981823043739956 := by
  rw [← sum_form (58 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[57]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_59 : (∑ j ∈ Finset.Icc 1 (59 - 1), tL j) = 814463356525897039733973 := by
  rw [← sum_form (59 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[58]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_60 : (∑ j ∈ Finset.Icc 1 (60 - 1), tL j) = 814467793374438424164339 := by
  rw [← sum_form (60 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[59]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_61 : (∑ j ∈ Finset.Icc 1 (61 - 1), tL j) = 814472156883272167794830 := by
  rw [← sum_form (61 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[60]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_62 : (∑ j ∈ Finset.Icc 1 (62 - 1), tL j) = 814472157228875977967899 := by
  rw [← sum_form (62 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[61]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_63 : (∑ j ∈ Finset.Icc 1 (63 - 1), tL j) = 814476244741523014341802 := by
  rw [← sum_form (63 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[62]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_64 : (∑ j ∈ Finset.Icc 1 (64 - 1), tL j) = 814480267881209567040963 := by
  rw [← sum_form (64 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[63]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_65 : (∑ j ∈ Finset.Icc 1 (65 - 1), tL j) = 814484228644118291164883 := by
  rw [← sum_form (65 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[64]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_66 : (∑ j ∈ Finset.Icc 1 (66 - 1), tL j) = 814499250960421786544468 := by
  rw [← sum_form (66 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[65]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_67 : (∑ j ∈ Finset.Icc 1 (67 - 1), tL j) = 814503205468351727194125 := by
  rw [← sum_form (67 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[66]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_68 : (∑ j ∈ Finset.Icc 1 (68 - 1), tL j) = 814503230159269877116469 := by
  rw [← sum_form (68 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[67]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_69 : (∑ j ∈ Finset.Icc 1 (69 - 1), tL j) = 814503254489723730979450 := by
  rw [← sum_form (69 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[68]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_70 : (∑ j ∈ Finset.Icc 1 (70 - 1), tL j) = 814506839097861519794382 := by
  rw [← sum_form (70 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[69]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_71 : (∑ j ∈ Finset.Icc 1 (71 - 1), tL j) = 814506870928684467151808 := by
  rw [← sum_form (71 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[70]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_72 : (∑ j ∈ Finset.Icc 1 (72 - 1), tL j) = 814509086627630475160201 := by
  rw [← sum_form (72 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[71]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_73 : (∑ j ∈ Finset.Icc 1 (73 - 1), tL j) = 814511271764235497860853 := by
  rw [← sum_form (73 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[72]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_74 : (∑ j ∈ Finset.Icc 1 (74 - 1), tL j) = 814520672016427760963001 := by
  rw [← sum_form (74 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[73]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_75 : (∑ j ∈ Finset.Icc 1 (75 - 1), tL j) = 814522861500304763060896 := by
  rw [← sum_form (75 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[74]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_76 : (∑ j ∈ Finset.Icc 1 (76 - 1), tL j) = 814525021983541343304651 := by
  rw [← sum_form (76 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[75]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_77 : (∑ j ∈ Finset.Icc 1 (77 - 1), tL j) = 814527154224357002321620 := by
  rw [← sum_form (77 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[76]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_78 : (∑ j ∈ Finset.Icc 1 (78 - 1), tL j) = 814527154823037190369696 := by
  rw [← sum_form (78 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[77]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_79 : (∑ j ∈ Finset.Icc 1 (79 - 1), tL j) = 814529178912454438610302 := by
  rw [← sum_form (79 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[78]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_80 : (∑ j ∈ Finset.Icc 1 (80 - 1), tL j) = 814537207148928844491508 := by
  rw [← sum_form (80 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[79]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_81 : (∑ j ∈ Finset.Icc 1 (81 - 1), tL j) = 814545135653175795142225 := by
  rw [← sum_form (81 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[80]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_82 : (∑ j ∈ Finset.Icc 1 (82 - 1), tL j) = 814552966872705188169476 := by
  rw [← sum_form (82 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[81]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_83 : (∑ j ∈ Finset.Icc 1 (83 - 1), tL j) = 814555036938555927396906 := by
  rw [← sum_form (83 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[82]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_84 : (∑ j ∈ Finset.Icc 1 (84 - 1), tL j) = 814562591928596380054328 := by
  rw [← sum_form (84 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[83]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_85 : (∑ j ∈ Finset.Icc 1 (85 - 1), tL j) = 814570057508370565848000 := by
  rw [← sum_form (85 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[84]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_86 : (∑ j ∈ Finset.Icc 1 (86 - 1), tL j) = 814572142538499251068645 := by
  rw [← sum_form (86 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[85]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_87 : (∑ j ∈ Finset.Icc 1 (87 - 1), tL j) = 814572176891273400631428 := by
  rw [← sum_form (87 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[86]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_88 : (∑ j ∈ Finset.Icc 1 (88 - 1), tL j) = 814573267894826934695978 := by
  rw [← sum_form (88 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[87]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_89 : (∑ j ∈ Finset.Icc 1 (89 - 1), tL j) = 814574346570392644567032 := by
  rw [← sum_form (89 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[88]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_90 : (∑ j ∈ Finset.Icc 1 (90 - 1), tL j) = 814574370567209367086123 := by
  rw [← sum_form (90 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[89]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_91 : (∑ j ∈ Finset.Icc 1 (91 - 1), tL j) = 814574394298862435290486 := by
  rw [← sum_form (91 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[90]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_92 : (∑ j ∈ Finset.Icc 1 (92 - 1), tL j) = 814575385535415830963643 := by
  rw [← sum_form (92 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[91]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_93 : (∑ j ∈ Finset.Icc 1 (93 - 1), tL j) = 814576366055688289522534 := by
  rw [← sum_form (93 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[92]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_94 : (∑ j ∈ Finset.Icc 1 (94 - 1), tL j) = 814580763147981457733137 := by
  rw [← sum_form (94 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[93]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_95 : (∑ j ∈ Finset.Icc 1 (95 - 1), tL j) = 814590876534024665381669 := by
  rw [← sum_form (95 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[94]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_96 : (∑ j ∈ Finset.Icc 1 (96 - 1), tL j) = 814608859325367300147446 := by
  rw [← sum_form (96 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[95]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_97 : (∑ j ∈ Finset.Icc 1 (97 - 1), tL j) = 814626655763186966315738 := by
  rw [← sum_form (97 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[96]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_98 : (∑ j ∈ Finset.Icc 1 (98 - 1), tL j) = 814636596079801165520930 := by
  rw [← sum_form (98 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[97]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_99 : (∑ j ∈ Finset.Icc 1 (99 - 1), tL j) = 814646435477752296679304 := by
  rw [← sum_form (99 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[98]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_100 : (∑ j ∈ Finset.Icc 1 (100 - 1), tL j) = 814656175985607949123616 := by
  rw [← sum_form (100 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[99]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_101 : (∑ j ∈ Finset.Icc 1 (101 - 1), tL j) = 814665819571379426758851 := by
  rw [← sum_form (101 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[100]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_102 : (∑ j ∈ Finset.Icc 1 (102 - 1), tL j) = 814670260355773834040060 := by
  rw [← sum_form (102 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[101]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_103 : (∑ j ∈ Finset.Icc 1 (103 - 1), tL j) = 814671534196949403887387 := by
  rw [← sum_form (103 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[102]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_104 : (∑ j ∈ Finset.Icc 1 (104 - 1), tL j) = 814671562710456984359078 := by
  rw [← sum_form (104 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[103]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_105 : (∑ j ∈ Finset.Icc 1 (105 - 1), tL j) = 814671590951103815498864 := by
  rw [← sum_form (105 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[104]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_106 : (∑ j ∈ Finset.Icc 1 (106 - 1), tL j) = 814672168514401222798971 := by
  rw [← sum_form (106 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[105]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_107 : (∑ j ∈ Finset.Icc 1 (107 - 1), tL j) = 814672193401938803277965 := by
  rw [← sum_form (107 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[106]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_108 : (∑ j ∈ Finset.Icc 1 (108 - 1), tL j) = 814672747487623129828130 := by
  rw [← sum_form (108 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[107]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_109 : (∑ j ∈ Finset.Icc 1 (109 - 1), tL j) = 814673296466454176091810 := by
  rw [← sum_form (109 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[108]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_111 : (∑ j ∈ Finset.Icc 1 (111 - 1), tL j) = 814682012028968273317409 := by
  rw [← sum_form (111 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[109]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_112 : (∑ j ∈ Finset.Icc 1 (112 - 1), tL j) = 814684596043080488029991 := by
  rw [← sum_form (112 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[110]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_113 : (∑ j ∈ Finset.Icc 1 (113 - 1), tL j) = 814687157087874235957249 := by
  rw [← sum_form (113 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[111]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_114 : (∑ j ∈ Finset.Icc 1 (114 - 1), tL j) = 814693032496368642719568 := by
  rw [← sum_form (114 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[112]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_116 : (∑ j ∈ Finset.Icc 1 (116 - 1), tL j) = 814709293190626619820646 := by
  rw [← sum_form (116 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[113]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_117 : (∑ j ∈ Finset.Icc 1 (117 - 1), tL j) = 814715051164902341920446 := by
  rw [← sum_form (117 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[114]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_119 : (∑ j ∈ Finset.Icc 1 (119 - 1), tL j) = 814723322500692935137605 := by
  rw [← sum_form (119 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[115]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_120 : (∑ j ∈ Finset.Icc 1 (120 - 1), tL j) = 814724003626725885118433 := by
  rw [← sum_form (120 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[116]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_121 : (∑ j ∈ Finset.Icc 1 (121 - 1), tL j) = 814724679100195333524027 := by
  rw [← sum_form (121 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[117]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_123 : (∑ j ∈ Finset.Icc 1 (123 - 1), tL j) = 814725354572266304936262 := by
  rw [← sum_form (123 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[118]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_125 : (∑ j ∈ Finset.Icc 1 (125 - 1), tL j) = 814726215269623772120447 := by
  rw [← sum_form (125 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[119]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_126 : (∑ j ∈ Finset.Icc 1 (126 - 1), tL j) = 814726640467724225677212 := by
  rw [← sum_form (126 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[120]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_128 : (∑ j ∈ Finset.Icc 1 (128 - 1), tL j) = 814727064844570716075149 := by
  rw [← sum_form (128 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[121]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_129 : (∑ j ∈ Finset.Icc 1 (129 - 1), tL j) = 814727067364834834219105 := by
  rw [← sum_form (129 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[122]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_131 : (∑ j ∈ Finset.Icc 1 (131 - 1), tL j) = 814727467760587186010978 := by
  rw [← sum_form (131 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[123]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_133 : (∑ j ∈ Finset.Icc 1 (133 - 1), tL j) = 814728472462584931500472 := by
  rw [← sum_form (133 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[124]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_135 : (∑ j ∈ Finset.Icc 1 (135 - 1), tL j) = 814728823073369774137337 := by
  rw [← sum_form (135 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[125]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_136 : (∑ j ∈ Finset.Icc 1 (136 - 1), tL j) = 814729168199201047322335 := by
  rw [← sum_form (136 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[126]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_138 : (∑ j ∈ Finset.Icc 1 (138 - 1), tL j) = 814729512341050805250344 := by
  rw [← sum_form (138 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[127]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_140 : (∑ j ∈ Finset.Icc 1 (140 - 1), tL j) = 814731533015806481008181 := by
  rw [← sum_form (140 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[128]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_142 : (∑ j ∈ Finset.Icc 1 (142 - 1), tL j) = 814733544457986811655685 := by
  rw [← sum_form (142 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[129]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_144 : (∑ j ∈ Finset.Icc 1 (144 - 1), tL j) = 814733818714479562303597 := by
  rw [← sum_form (144 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[130]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_147 : (∑ j ∈ Finset.Icc 1 (147 - 1), tL j) = 814737993208399482383530 := by
  rw [← sum_form (147 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[131]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_149 : (∑ j ∈ Finset.Icc 1 (149 - 1), tL j) = 814743383506500374240015 := by
  rw [← sum_form (149 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[132]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_151 : (∑ j ∈ Finset.Icc 1 (151 - 1), tL j) = 814745728075630057207397 := by
  rw [← sum_form (151 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[133]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_153 : (∑ j ∈ Finset.Icc 1 (153 - 1), tL j) = 814746307852855500453991 := by
  rw [← sum_form (153 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[134]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_156 : (∑ j ∈ Finset.Icc 1 (156 - 1), tL j) = 814746874835863579681976 := by
  rw [← sum_form (156 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[135]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_158 : (∑ j ∈ Finset.Icc 1 (158 - 1), tL j) = 814747153169396364020090 := by
  rw [← sum_form (158 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[136]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_161 : (∑ j ∈ Finset.Icc 1 (161 - 1), tL j) = 814749486793847933013566 := by
  rw [← sum_form (161 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[137]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_163 : (∑ j ∈ Finset.Icc 1 (163 - 1), tL j) = 814753970062223194819686 := by
  rw [← sum_form (163 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[138]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_166 : (∑ j ∈ Finset.Icc 1 (166 - 1), tL j) = 814756290578060243899964 := by
  rw [← sum_form (166 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[139]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_169 : (∑ j ∈ Finset.Icc 1 (169 - 1), tL j) = 814757853935709824149448 := by
  rw [← sum_form (169 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[140]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_172 : (∑ j ∈ Finset.Icc 1 (172 - 1), tL j) = 814758146590386143194538 := by
  rw [← sum_form (172 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[141]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_175 : (∑ j ∈ Finset.Icc 1 (175 - 1), tL j) = 814758916858260317128155 := by
  rw [← sum_form (175 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[142]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_178 : (∑ j ∈ Finset.Icc 1 (178 - 1), tL j) = 814760306092508068148364 := by
  rw [← sum_form (178 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[143]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_181 : (∑ j ∈ Finset.Icc 1 (181 - 1), tL j) = 814760568708878946634534 := by
  rw [← sum_form (181 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[144]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_185 : (∑ j ∈ Finset.Icc 1 (185 - 1), tL j) = 814763709198140909341538 := by
  rw [← sum_form (185 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[145]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_188 : (∑ j ∈ Finset.Icc 1 (188 - 1), tL j) = 814764552104220173668477 := by
  rw [← sum_form (188 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[146]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_192 : (∑ j ∈ Finset.Icc 1 (192 - 1), tL j) = 814766627795374718079367 := by
  rw [← sum_form (192 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[147]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_196 : (∑ j ∈ Finset.Icc 1 (196 - 1), tL j) = 814773514698191776907367 := by
  rw [← sum_form (196 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[148]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_200 : (∑ j ∈ Finset.Icc 1 (200 - 1), tL j) = 814787124536256389869429 := by
  rw [← sum_form (200 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[149]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_204 : (∑ j ∈ Finset.Icc 1 (204 - 1), tL j) = 814798535142692262871650 := by
  rw [← sum_form (204 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[150]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_208 : (∑ j ∈ Finset.Icc 1 (208 - 1), tL j) = 814800735206215830930218 := by
  rw [← sum_form (208 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[151]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_212 : (∑ j ∈ Finset.Icc 1 (212 - 1), tL j) = 814800990484045683401863 := by
  rw [← sum_form (212 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[152]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_217 : (∑ j ∈ Finset.Icc 1 (217 - 1), tL j) = 814802829506282444599026 := by
  rw [← sum_form (217 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[153]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_222 : (∑ j ∈ Finset.Icc 1 (222 - 1), tL j) = 814817040090590767167086 := by
  rw [← sum_form (222 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[154]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_227 : (∑ j ∈ Finset.Icc 1 (227 - 1), tL j) = 814829682765202970473732 := by
  rw [← sum_form (227 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[155]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_232 : (∑ j ∈ Finset.Icc 1 (232 - 1), tL j) = 814836367931594513690119 := by
  rw [← sum_form (232 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[156]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_238 : (∑ j ∈ Finset.Icc 1 (238 - 1), tL j) = 814838284369877633481956 := by
  rw [← sum_form (238 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[157]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_243 : (∑ j ∈ Finset.Icc 1 (243 - 1), tL j) = 814838804460172652248188 := by
  rw [← sum_form (243 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[158]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_250 : (∑ j ∈ Finset.Icc 1 (250 - 1), tL j) = 814838944055129192533670 := by
  rw [← sum_form (250 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[159]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_256 : (∑ j ∈ Finset.Icc 1 (256 - 1), tL j) = 814839474107652813002670 := by
  rw [← sum_form (256 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[160]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_263 : (∑ j ∈ Finset.Icc 1 (263 - 1), tL j) = 814839677121270131769719 := by
  rw [← sum_form (263 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[161]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_270 : (∑ j ∈ Finset.Icc 1 (270 - 1), tL j) = 814839903574288052891737 := by
  rw [← sum_form (270 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[162]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_277 : (∑ j ∈ Finset.Icc 1 (277 - 1), tL j) = 814840231109161111896435 := by
  rw [← sum_form (277 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[163]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_285 : (∑ j ∈ Finset.Icc 1 (285 - 1), tL j) = 814842315410583624090843 := by
  rw [← sum_form (285 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[164]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_294 : (∑ j ∈ Finset.Icc 1 (294 - 1), tL j) = 814852837678952743218944 := by
  rw [← sum_form (294 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[165]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_303 : (∑ j ∈ Finset.Icc 1 (303 - 1), tL j) = 814858876006057100768091 := by
  rw [← sum_form (303 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[166]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_312 : (∑ j ∈ Finset.Icc 1 (312 - 1), tL j) = 814858997491764599490629 := by
  rw [← sum_form (312 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[167]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_322 : (∑ j ∈ Finset.Icc 1 (322 - 1), tL j) = 814860147414850741855393 := by
  rw [← sum_form (322 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[168]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_333 : (∑ j ∈ Finset.Icc 1 (333 - 1), tL j) = 814860935934406101279024 := by
  rw [← sum_form (333 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[169]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_344 : (∑ j ∈ Finset.Icc 1 (344 - 1), tL j) = 814864934316253873718808 := by
  rw [← sum_form (344 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[170]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_357 : (∑ j ∈ Finset.Icc 1 (357 - 1), tL j) = 814868332039050124014032 := by
  rw [← sum_form (357 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[171]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_370 : (∑ j ∈ Finset.Icc 1 (370 - 1), tL j) = 814869116035358964525947 := by
  rw [← sum_form (370 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[172]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_384 : (∑ j ∈ Finset.Icc 1 (384 - 1), tL j) = 814869262063102535822158 := by
  rw [← sum_form (384 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[173]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_400 : (∑ j ∈ Finset.Icc 1 (400 - 1), tL j) = 814870669641628027080593 := by
  rw [← sum_form (400 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[174]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_416 : (∑ j ∈ Finset.Icc 1 (416 - 1), tL j) = 814871620711775968342585 := by
  rw [← sum_form (416 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[175]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_434 : (∑ j ∈ Finset.Icc 1 (434 - 1), tL j) = 814872793607830624273594 := by
  rw [← sum_form (434 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[176]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_454 : (∑ j ∈ Finset.Icc 1 (454 - 1), tL j) = 814877672509520952991541 := by
  rw [← sum_form (454 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[177]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_476 : (∑ j ∈ Finset.Icc 1 (476 - 1), tL j) = 814880927199265743991863 := by
  rw [← sum_form (476 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[178]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_500 : (∑ j ∈ Finset.Icc 1 (500 - 1), tL j) = 814883028646840459530129 := by
  rw [← sum_form (500 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[179]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_526 : (∑ j ∈ Finset.Icc 1 (526 - 1), tL j) = 814884171263854139063923 := by
  rw [← sum_form (526 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[180]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_555 : (∑ j ∈ Finset.Icc 1 (555 - 1), tL j) = 814886467974101476465455 := by
  rw [← sum_form (555 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[181]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_588 : (∑ j ∈ Finset.Icc 1 (588 - 1), tL j) = 814895555831647186699164 := by
  rw [← sum_form (588 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[182]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_625 : (∑ j ∈ Finset.Icc 1 (625 - 1), tL j) = 814900306334343396473753 := by
  rw [← sum_form (625 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[183]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_666 : (∑ j ∈ Finset.Icc 1 (666 - 1), tL j) = 814903394838842171627485 := by
  rw [← sum_form (666 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[184]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_714 : (∑ j ∈ Finset.Icc 1 (714 - 1), tL j) = 814910355140425034177963 := by
  rw [← sum_form (714 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[185]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_769 : (∑ j ∈ Finset.Icc 1 (769 - 1), tL j) = 814910598397306509960473 := by
  rw [← sum_form (769 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[186]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_833 : (∑ j ∈ Finset.Icc 1 (833 - 1), tL j) = 814911255162384049335592 := by
  rw [← sum_form (833 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[187]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_909 : (∑ j ∈ Finset.Icc 1 (909 - 1), tL j) = 814911695346378365906568 := by
  rw [← sum_form (909 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[188]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_1000 : (∑ j ∈ Finset.Icc 1 (1000 - 1), tL j) = 814914091300464978349431 := by
  rw [← sum_form (1000 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[189]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_1111 : (∑ j ∈ Finset.Icc 1 (1111 - 1), tL j) = 814916714947096073557077 := by
  rw [← sum_form (1111 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[190]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_1250 : (∑ j ∈ Finset.Icc 1 (1250 - 1), tL j) = 814919629940971464241051 := by
  rw [← sum_form (1250 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[191]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_1428 : (∑ j ∈ Finset.Icc 1 (1428 - 1), tL j) = 814922991664377548185137 := by
  rw [← sum_form (1428 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[192]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_1666 : (∑ j ∈ Finset.Icc 1 (1666 - 1), tL j) = 814925511599626769936967 := by
  rw [← sum_form (1666 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[193]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_2000 : (∑ j ∈ Finset.Icc 1 (2000 - 1), tL j) = 814927680050443500176757 := by
  rw [← sum_form (2000 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[194]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_2500 : (∑ j ∈ Finset.Icc 1 (2500 - 1), tL j) = 814929802657645658717868 := by
  rw [← sum_form (2500 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[195]?) hTabA
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_3333 : (∑ j ∈ Finset.Icc 1 (3333 - 1), tL j) = 814935125515553732946690 := by
  rw [← sum_form (3333 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[0]?) hTabB
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_5000 : (∑ j ∈ Finset.Icc 1 (5000 - 1), tL j) = 814937987166246897367623 := by
  rw [← sum_form (5000 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[1]?) hTabB
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx

theorem sm_10000 : (∑ j ∈ Finset.Icc 1 (10000 - 1), tL j) = 814940420740572327349256 := by
  rw [← sum_form (10000 - 1)]
  have hidx := congrArg (fun l : List ℕ => l[2]?) hTabB
  simp only [keysA, valsA, keysB, valsB, List.getElem?_map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.some.injEq] at hidx
  exact hidx
theorem hval : ([cP + tailV - 0, cP + tailV - 693147073758398942546725, cP + tailV - 794513350751989166731925, cP + tailV - 802504519430904684557103, cP + tailV - 808702951411580525109667, cP + tailV - 808905530919064533153571, cP + tailV - 811645987449066550560479, cP + tailV - 811658099139990230619654, cP + tailV - 811668782408512971595668, cP + tailV - 811678338917852010991920, cP + tailV - 812458542430360189003130, cP + tailV - 812458558736533725431771, cP + tailV - 812458573736759222103201, cP + tailV - 812902031931500591822497, cP + tailV - 812904455936766393416093, cP + tailV - 813142555178833268684088, cP + tailV - 813366215037320568671862, cP + tailV - 813366424810211322180289, cP + tailV - 813366623238343369253614, cP + tailV - 813498554577108024946158, cP + tailV - 813624047621647760676261, cP + tailV - 813624493756511504233085, cP + tailV - 813704248157559356249604, cP + tailV - 813704301593485225568519, cP + tailV - 813704352847734093134126, cP + tailV - 813704402091486456488217, cP + tailV - 813757025393293976355376, cP + tailV - 813807734690680044379283, cP + tailV - 813856664342639988795892, cP + tailV - 813856941307311292630742, cP + tailV - 813887394193661787181816, cP + tailV - 814012339482252475863159, cP + tailV - 814133439684040700142875, cP + tailV - 814164836391270556216893, cP + tailV - 814165100478357962086336, cP + tailV - 814183494945864059086261, cP + tailV - 814201385391410359711579, cP + tailV - 814201443327904958105116, cP + tailV - 814217473258739828334101, cP + tailV - 814281996223850581206538, cP + tailV - 814344925865373551518226, cP + tailV - 814361332094534321420294, cP + tailV - 814361454749452290789666, cP + tailV - 814371566787600029827380, cP + tailV - 814381451569587276721884, cP + tailV - 814391119085929776187784, cP + tailV - 814391131718896112416905, cP + tailV - 814399988193793407995329, cP + tailV - 814408662047884086634056, cP + tailV - 814417160660555261425545, cP + tailV - 814425490972755523385712, cP + tailV - 814425506782793787155733, cP + tailV - 814425522291670042576676, cP + tailV - 814432828350889667959382, cP + tailV - 814440000346383079123365, cP + tailV - 814440045809160079912455, cP + tailV - 814440090467243712074055, cP + tailV - 814444517981823043739956, cP + tailV - 814463356525897039733973, cP + tailV - 814467793374438424164339, cP + tailV - 814472156883272167794830, cP + tailV - 814472157228875977967899, cP + tailV - 814476244741523014341802, cP + tailV - 814480267881209567040963, cP + tailV - 814484228644118291164883, cP + tailV - 814499250960421786544468, cP + tailV - 814503205468351727194125, cP + tailV - 814503230159269877116469, cP + tailV - 814503254489723730979450, cP + tailV - 814506839097861519794382, cP + tailV - 814506870928684467151808, cP + tailV - 814509086627630475160201, cP + tailV - 814511271764235497860853, cP + tailV - 814520672016427760963001, cP + tailV - 814522861500304763060896, cP + tailV - 814525021983541343304651, cP + tailV - 814527154224357002321620, cP + tailV - 814527154823037190369696, cP + tailV - 814529178912454438610302, cP + tailV - 814537207148928844491508, cP + tailV - 814545135653175795142225, cP + tailV - 814552966872705188169476, cP + tailV - 814555036938555927396906, cP + tailV - 814562591928596380054328, cP + tailV - 814570057508370565848000, cP + tailV - 814572142538499251068645, cP + tailV - 814572176891273400631428, cP + tailV - 814573267894826934695978, cP + tailV - 814574346570392644567032, cP + tailV - 814574370567209367086123, cP + tailV - 814574394298862435290486, cP + tailV - 814575385535415830963643, cP + tailV - 814576366055688289522534, cP + tailV - 814580763147981457733137, cP + tailV - 814590876534024665381669, cP + tailV - 814608859325367300147446, cP + tailV - 814626655763186966315738, cP + tailV - 814636596079801165520930, cP + tailV - 814646435477752296679304, cP + tailV - 814656175985607949123616, cP + tailV - 814665819571379426758851, cP + tailV - 814670260355773834040060, cP + tailV - 814671534196949403887387, cP + tailV - 814671562710456984359078, cP + tailV - 814671590951103815498864, cP + tailV - 814672168514401222798971, cP + tailV - 814672193401938803277965, cP + tailV - 814672747487623129828130, cP + tailV - 814673296466454176091810, cP + tailV - 814682012028968273317409, cP + tailV - 814684596043080488029991, cP + tailV - 814687157087874235957249, cP + tailV - 814693032496368642719568, cP + tailV - 814709293190626619820646, cP + tailV - 814715051164902341920446, cP + tailV - 814723322500692935137605, cP + tailV - 814724003626725885118433, cP + tailV - 814724679100195333524027, cP + tailV - 814725354572266304936262, cP + tailV - 814726215269623772120447, cP + tailV - 814726640467724225677212, cP + tailV - 814727064844570716075149, cP + tailV - 814727067364834834219105, cP + tailV - 814727467760587186010978, cP + tailV - 814728472462584931500472, cP + tailV - 814728823073369774137337, cP + tailV - 814729168199201047322335, cP + tailV - 814729512341050805250344, cP + tailV - 814731533015806481008181, cP + tailV - 814733544457986811655685, cP + tailV - 814733818714479562303597, cP + tailV - 814737993208399482383530, cP + tailV - 814743383506500374240015, cP + tailV - 814745728075630057207397, cP + tailV - 814746307852855500453991, cP + tailV - 814746874835863579681976, cP + tailV - 814747153169396364020090, cP + tailV - 814749486793847933013566, cP + tailV - 814753970062223194819686, cP + tailV - 814756290578060243899964, cP + tailV - 814757853935709824149448, cP + tailV - 814758146590386143194538, cP + tailV - 814758916858260317128155, cP + tailV - 814760306092508068148364, cP + tailV - 814760568708878946634534, cP + tailV - 814763709198140909341538, cP + tailV - 814764552104220173668477, cP + tailV - 814766627795374718079367, cP + tailV - 814773514698191776907367, cP + tailV - 814787124536256389869429, cP + tailV - 814798535142692262871650, cP + tailV - 814800735206215830930218, cP + tailV - 814800990484045683401863, cP + tailV - 814802829506282444599026, cP + tailV - 814817040090590767167086, cP + tailV - 814829682765202970473732, cP + tailV - 814836367931594513690119, cP + tailV - 814838284369877633481956, cP + tailV - 814838804460172652248188, cP + tailV - 814838944055129192533670, cP + tailV - 814839474107652813002670, cP + tailV - 814839677121270131769719, cP + tailV - 814839903574288052891737, cP + tailV - 814840231109161111896435, cP + tailV - 814842315410583624090843, cP + tailV - 814852837678952743218944, cP + tailV - 814858876006057100768091, cP + tailV - 814858997491764599490629, cP + tailV - 814860147414850741855393, cP + tailV - 814860935934406101279024, cP + tailV - 814864934316253873718808, cP + tailV - 814868332039050124014032, cP + tailV - 814869116035358964525947, cP + tailV - 814869262063102535822158, cP + tailV - 814870669641628027080593, cP + tailV - 814871620711775968342585, cP + tailV - 814872793607830624273594, cP + tailV - 814877672509520952991541, cP + tailV - 814880927199265743991863, cP + tailV - 814883028646840459530129, cP + tailV - 814884171263854139063923, cP + tailV - 814886467974101476465455, cP + tailV - 814895555831647186699164, cP + tailV - 814900306334343396473753, cP + tailV - 814903394838842171627485, cP + tailV - 814910355140425034177963, cP + tailV - 814910598397306509960473, cP + tailV - 814911255162384049335592, cP + tailV - 814911695346378365906568, cP + tailV - 814914091300464978349431, cP + tailV - 814916714947096073557077, cP + tailV - 814919629940971464241051, cP + tailV - 814922991664377548185137, cP + tailV - 814925511599626769936967, cP + tailV - 814927680050443500176757, cP + tailV - 814929802657645658717868, cP + tailV - 814935125515553732946690, cP + tailV - 814937987166246897367623, cP + tailV - 814940420740572327349256]).map (fun N => (lam2 N, cdiv N (lam2 N))) = [(549755813888, 1482550931899), (274877906944, 443447499267), (137438953472, 149358263620), (68719476736, 182429718048), (68719476736, 92230661317), (68719476736, 89282741497), (34359738368, 98807700770), (34359738368, 98455204171), (34359738368, 98144280135), (34359738368, 97866149107), (34359738368, 75159238358), (34359738368, 75158763785), (34359738368, 75158327221), (34359738368, 62251995107), (34359738368, 62181447269), (34359738368, 55251847296), (34359738368, 48742488694), (34359738368, 48736383500), (34359738368, 48730608481), (34359738368, 44890901166), (34359738368, 41238572874), (34359738368, 41225588640), (34359738368, 38904430074), (34359738368, 38902874884), (34359738368, 38901383189), (34359738368, 38899950007), (34359738368, 37368410353), (34359738368, 35892575560), (34359738368, 34468535265), (34359738368, 34460474532), (17179869184, 67148357781), (17179869184, 59875584790), (17179869184, 52826625307), (17179869184, 50999096419), (17179869184, 50983724528), (17179869184, 49913025600), (17179869184, 48871664612), (17179869184, 48868292265), (17179869184, 47935227486), (17179869184, 44179496612), (17179869184, 40516509377), (17179869184, 39561541153), (17179869184, 39554401697), (17179869184, 38965803609), (17179869184, 38390433571), (17179869184, 37827710058), (17179869184, 37826974723), (17179869184, 37311460035), (17179869184, 36806575277), (17179869184, 36311890912), (17179869184, 35827002925), (17179869184, 35826082659), (17179869184, 35825179924), (17179869184, 35399911306), (17179869184, 34982446224), (17179869184, 34979799943), (17179869184, 34977200500), (17179869184, 34719485233), (17179869184, 33622937647), (17179869184, 33364679072), (17179869184, 33110689429), (17179869184, 33110669312), (17179869184, 32872744762), (17179869184, 32638567211), (17179869184, 32408020467), (17179869184, 31533606574), (17179869184, 31303423917), (17179869184, 31301986716), (17179869184, 31300570497), (17179869184, 31091918843), (17179869184, 31090066045), (17179869184, 30961095392), (17179869184, 30833903701), (17179869184, 30286737009), (17179869184, 30159292274), (17179869184, 30033535598), (17179869184, 29909422848), (17179869184, 29909388000), (17179869184, 29791570490), (17179869184, 29324265623), (17179869184, 28862765937), (17179869184, 28406928966), (17179869184, 28286435275), (17179869184, 27846676976), (17179869184, 27412123040), (17179869184, 27290758313), (17179869184, 27288758719), (17179869184, 27225253954), (17179869184, 27162466772), (17179869184, 27161069974), (17179869184, 27159688610), (17179869184, 27101991049), (17179869184, 27044917257), (17179869184, 26788972800), (17179869184, 26200296254), (17179869184, 25153560034), (17179869184, 24117671015), (17179869184, 23539068437), (17179869184, 22966340097), (17179869184, 22399367919), (17179869184, 21838037348), (17179869184, 21579549676), (17179869184, 21505402361), (17179869184, 21503742656), (17179869184, 21502098834), (17179869184, 21468480226), (17179869184, 21467031580), (17179869184, 21434779549), (17179869184, 21402824775), (17179869184, 20895512267), (17179869184, 20745102850), (17179869184, 20596030423), (17179869184, 20254036638), (17179869184, 19307539660), (17179869184, 18972381446), (17179869184, 18490926337), (17179869184, 18451279584), (17179869184, 18411961853), (17179869184, 18372644204), (17179869184, 18322545024), (17179869184, 18297795237), (17179869184, 18273093254), (17179869184, 18272946555), (17179869184, 18249640455), (17179869184, 18191159102), (17179869184, 18170750868), (17179869184, 18150661901), (17179869184, 18130630208), (17179869184, 18013011457), (17179869184, 17895930113), (17179869184, 17879966284), (17179869184, 17636978758), (17179869184, 17323222113), (17179869184, 17186750229), (8589934592, 34306005504), (8589934592, 34239999995), (8589934592, 34207597707), (8589934592, 33935928066), (8589934592, 33414006935), (8589934592, 33143863337), (8589934592, 32961864553), (8589934592, 32927795065), (8589934592, 32838124082), (8589934592, 32676395930), (8589934592, 32645823361), (8589934592, 32280222293), (8589934592, 32182095110), (8589934592, 31940452857), (8589934592, 31138711849), (8589934592, 29554318170), (8589934592, 28225948750), (8589934592, 27969827647), (8589934592, 27940109396), (8589934592, 27726019030), (8589934592, 26071689285), (8589934592, 24599888251), (8589934592, 23821632454), (8589934592, 23598529675), (8589934592, 23537983196), (8589934592, 23521732204), (8589934592, 23460025969), (8589934592, 23436392073), (8589934592, 23410029472), (8589934592, 23371899395), (8589934592, 23129254774), (8589934592, 21904301515), (8589934592, 21201347722), (8589934592, 21187204924), (8589934592, 21053336258), (8589934592, 20961540500), (8589934592, 20496067591), (8589934592, 20100520598), (8589934592, 20009251415), (8589934592, 19992251548), (8589934592, 19828387841), (8589934592, 19717668704), (8589934592, 19581125632), (8589934592, 19013146722), (8589934592, 18634250968), (8589934592, 18389610272), (8589934592, 18256592145), (8589934592, 17989219882), (8589934592, 16931254021), (8589934592, 16378222721), (8589934592, 16018673476), (8589934592, 15208387727), (8589934592, 15180068899), (8589934592, 15103611381), (8589934592, 15052367220), (8589934592, 14773441454), (8589934592, 14468008787), (8589934592, 14128658837), (8589934592, 13737302724), (8589934592, 13443943651), (8589934592, 13191502752), (8589934592, 12944398751), (8589934592, 12324736535), (8589934592, 11991596548), (8589934592, 11708291210)] := by
  decide +kernel

end G2TvAll

theorem solution :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 119, 120, 121, 123, 125, 126, 128, 129, 131, 133, 135, 136, 138, 140, 142, 144, 147, 149, 151, 153, 156, 158, 161, 163, 166, 169, 172, 175, 178, 181, 185, 188, 192, 196, 200, 204, 208, 212, 217, 222, 227, 232, 238, 243, 250, 256, 263, 270, 277, 285, 294, 303, 312, 322, 333, 344, 357, 370, 384, 400, 416, 434, 454, 476, 500, 526, 555, 588, 625, 666, 714, 769, 833, 909, 1000, 1111, 1250, 1428, 1666, 2000, 2500, 3333, 5000, 10000].map (fun k => sV.tv.get (1, 0) k)) = [(549755813888, 1482550931899), (274877906944, 443447499267), (137438953472, 149358263620), (68719476736, 182429718048), (68719476736, 92230661317), (68719476736, 89282741497), (34359738368, 98807700770), (34359738368, 98455204171), (34359738368, 98144280135), (34359738368, 97866149107), (34359738368, 75159238358), (34359738368, 75158763785), (34359738368, 75158327221), (34359738368, 62251995107), (34359738368, 62181447269), (34359738368, 55251847296), (34359738368, 48742488694), (34359738368, 48736383500), (34359738368, 48730608481), (34359738368, 44890901166), (34359738368, 41238572874), (34359738368, 41225588640), (34359738368, 38904430074), (34359738368, 38902874884), (34359738368, 38901383189), (34359738368, 38899950007), (34359738368, 37368410353), (34359738368, 35892575560), (34359738368, 34468535265), (34359738368, 34460474532), (17179869184, 67148357781), (17179869184, 59875584790), (17179869184, 52826625307), (17179869184, 50999096419), (17179869184, 50983724528), (17179869184, 49913025600), (17179869184, 48871664612), (17179869184, 48868292265), (17179869184, 47935227486), (17179869184, 44179496612), (17179869184, 40516509377), (17179869184, 39561541153), (17179869184, 39554401697), (17179869184, 38965803609), (17179869184, 38390433571), (17179869184, 37827710058), (17179869184, 37826974723), (17179869184, 37311460035), (17179869184, 36806575277), (17179869184, 36311890912), (17179869184, 35827002925), (17179869184, 35826082659), (17179869184, 35825179924), (17179869184, 35399911306), (17179869184, 34982446224), (17179869184, 34979799943), (17179869184, 34977200500), (17179869184, 34719485233), (17179869184, 33622937647), (17179869184, 33364679072), (17179869184, 33110689429), (17179869184, 33110669312), (17179869184, 32872744762), (17179869184, 32638567211), (17179869184, 32408020467), (17179869184, 31533606574), (17179869184, 31303423917), (17179869184, 31301986716), (17179869184, 31300570497), (17179869184, 31091918843), (17179869184, 31090066045), (17179869184, 30961095392), (17179869184, 30833903701), (17179869184, 30286737009), (17179869184, 30159292274), (17179869184, 30033535598), (17179869184, 29909422848), (17179869184, 29909388000), (17179869184, 29791570490), (17179869184, 29324265623), (17179869184, 28862765937), (17179869184, 28406928966), (17179869184, 28286435275), (17179869184, 27846676976), (17179869184, 27412123040), (17179869184, 27290758313), (17179869184, 27288758719), (17179869184, 27225253954), (17179869184, 27162466772), (17179869184, 27161069974), (17179869184, 27159688610), (17179869184, 27101991049), (17179869184, 27044917257), (17179869184, 26788972800), (17179869184, 26200296254), (17179869184, 25153560034), (17179869184, 24117671015), (17179869184, 23539068437), (17179869184, 22966340097), (17179869184, 22399367919), (17179869184, 21838037348), (17179869184, 21579549676), (17179869184, 21505402361), (17179869184, 21503742656), (17179869184, 21502098834), (17179869184, 21468480226), (17179869184, 21467031580), (17179869184, 21434779549), (17179869184, 21402824775), (17179869184, 20895512267), (17179869184, 20745102850), (17179869184, 20596030423), (17179869184, 20254036638), (17179869184, 19307539660), (17179869184, 18972381446), (17179869184, 18490926337), (17179869184, 18451279584), (17179869184, 18411961853), (17179869184, 18372644204), (17179869184, 18322545024), (17179869184, 18297795237), (17179869184, 18273093254), (17179869184, 18272946555), (17179869184, 18249640455), (17179869184, 18191159102), (17179869184, 18170750868), (17179869184, 18150661901), (17179869184, 18130630208), (17179869184, 18013011457), (17179869184, 17895930113), (17179869184, 17879966284), (17179869184, 17636978758), (17179869184, 17323222113), (17179869184, 17186750229), (8589934592, 34306005504), (8589934592, 34239999995), (8589934592, 34207597707), (8589934592, 33935928066), (8589934592, 33414006935), (8589934592, 33143863337), (8589934592, 32961864553), (8589934592, 32927795065), (8589934592, 32838124082), (8589934592, 32676395930), (8589934592, 32645823361), (8589934592, 32280222293), (8589934592, 32182095110), (8589934592, 31940452857), (8589934592, 31138711849), (8589934592, 29554318170), (8589934592, 28225948750), (8589934592, 27969827647), (8589934592, 27940109396), (8589934592, 27726019030), (8589934592, 26071689285), (8589934592, 24599888251), (8589934592, 23821632454), (8589934592, 23598529675), (8589934592, 23537983196), (8589934592, 23521732204), (8589934592, 23460025969), (8589934592, 23436392073), (8589934592, 23410029472), (8589934592, 23371899395), (8589934592, 23129254774), (8589934592, 21904301515), (8589934592, 21201347722), (8589934592, 21187204924), (8589934592, 21053336258), (8589934592, 20961540500), (8589934592, 20496067591), (8589934592, 20100520598), (8589934592, 20009251415), (8589934592, 19992251548), (8589934592, 19828387841), (8589934592, 19717668704), (8589934592, 19581125632), (8589934592, 19013146722), (8589934592, 18634250968), (8589934592, 18389610272), (8589934592, 18256592145), (8589934592, 17989219882), (8589934592, 16931254021), (8589934592, 16378222721), (8589934592, 16018673476), (8589934592, 15208387727), (8589934592, 15180068899), (8589934592, 15103611381), (8589934592, 15052367220), (8589934592, 14773441454), (8589934592, 14468008787), (8589934592, 14128658837), (8589934592, 13737302724), (8589934592, 13443943651), (8589934592, 13191502752), (8589934592, 12944398751), (8589934592, 12324736535), (8589934592, 11991596548), (8589934592, 11708291210)] := by
  simp only [List.map_cons, List.map_nil]
  rw [G2TvAll.tvS 1 (by decide) (by decide), G2TvAll.tvS 2 (by decide) (by decide), G2TvAll.tvS 3 (by decide) (by decide), G2TvAll.tvS 4 (by decide) (by decide), G2TvAll.tvS 5 (by decide) (by decide), G2TvAll.tvS 6 (by decide) (by decide), G2TvAll.tvS 7 (by decide) (by decide), G2TvAll.tvS 8 (by decide) (by decide), G2TvAll.tvS 9 (by decide) (by decide), G2TvAll.tvS 10 (by decide) (by decide)]
  rw [G2TvAll.tvS 11 (by decide) (by decide), G2TvAll.tvS 12 (by decide) (by decide), G2TvAll.tvS 13 (by decide) (by decide), G2TvAll.tvS 14 (by decide) (by decide), G2TvAll.tvS 15 (by decide) (by decide), G2TvAll.tvS 16 (by decide) (by decide), G2TvAll.tvS 17 (by decide) (by decide), G2TvAll.tvS 18 (by decide) (by decide), G2TvAll.tvS 19 (by decide) (by decide), G2TvAll.tvS 20 (by decide) (by decide)]
  rw [G2TvAll.tvS 21 (by decide) (by decide), G2TvAll.tvS 22 (by decide) (by decide), G2TvAll.tvS 23 (by decide) (by decide), G2TvAll.tvS 24 (by decide) (by decide), G2TvAll.tvS 25 (by decide) (by decide), G2TvAll.tvS 26 (by decide) (by decide), G2TvAll.tvS 27 (by decide) (by decide), G2TvAll.tvS 28 (by decide) (by decide), G2TvAll.tvS 29 (by decide) (by decide), G2TvAll.tvS 30 (by decide) (by decide)]
  rw [G2TvAll.tvS 31 (by decide) (by decide), G2TvAll.tvS 32 (by decide) (by decide), G2TvAll.tvS 33 (by decide) (by decide), G2TvAll.tvS 34 (by decide) (by decide), G2TvAll.tvS 35 (by decide) (by decide), G2TvAll.tvS 36 (by decide) (by decide), G2TvAll.tvS 37 (by decide) (by decide), G2TvAll.tvS 38 (by decide) (by decide), G2TvAll.tvS 39 (by decide) (by decide), G2TvAll.tvS 40 (by decide) (by decide)]
  rw [G2TvAll.tvS 41 (by decide) (by decide), G2TvAll.tvS 42 (by decide) (by decide), G2TvAll.tvS 43 (by decide) (by decide), G2TvAll.tvS 44 (by decide) (by decide), G2TvAll.tvS 45 (by decide) (by decide), G2TvAll.tvS 46 (by decide) (by decide), G2TvAll.tvS 47 (by decide) (by decide), G2TvAll.tvS 48 (by decide) (by decide), G2TvAll.tvS 49 (by decide) (by decide), G2TvAll.tvS 50 (by decide) (by decide)]
  rw [G2TvAll.tvS 51 (by decide) (by decide), G2TvAll.tvS 52 (by decide) (by decide), G2TvAll.tvS 53 (by decide) (by decide), G2TvAll.tvS 54 (by decide) (by decide), G2TvAll.tvS 55 (by decide) (by decide), G2TvAll.tvS 56 (by decide) (by decide), G2TvAll.tvS 57 (by decide) (by decide), G2TvAll.tvS 58 (by decide) (by decide), G2TvAll.tvS 59 (by decide) (by decide), G2TvAll.tvS 60 (by decide) (by decide)]
  rw [G2TvAll.tvS 61 (by decide) (by decide), G2TvAll.tvS 62 (by decide) (by decide), G2TvAll.tvS 63 (by decide) (by decide), G2TvAll.tvS 64 (by decide) (by decide), G2TvAll.tvS 65 (by decide) (by decide), G2TvAll.tvS 66 (by decide) (by decide), G2TvAll.tvS 67 (by decide) (by decide), G2TvAll.tvS 68 (by decide) (by decide), G2TvAll.tvS 69 (by decide) (by decide), G2TvAll.tvS 70 (by decide) (by decide)]
  rw [G2TvAll.tvS 71 (by decide) (by decide), G2TvAll.tvS 72 (by decide) (by decide), G2TvAll.tvS 73 (by decide) (by decide), G2TvAll.tvS 74 (by decide) (by decide), G2TvAll.tvS 75 (by decide) (by decide), G2TvAll.tvS 76 (by decide) (by decide), G2TvAll.tvS 77 (by decide) (by decide), G2TvAll.tvS 78 (by decide) (by decide), G2TvAll.tvS 79 (by decide) (by decide), G2TvAll.tvS 80 (by decide) (by decide)]
  rw [G2TvAll.tvS 81 (by decide) (by decide), G2TvAll.tvS 82 (by decide) (by decide), G2TvAll.tvS 83 (by decide) (by decide), G2TvAll.tvS 84 (by decide) (by decide), G2TvAll.tvS 85 (by decide) (by decide), G2TvAll.tvS 86 (by decide) (by decide), G2TvAll.tvS 87 (by decide) (by decide), G2TvAll.tvS 88 (by decide) (by decide), G2TvAll.tvS 89 (by decide) (by decide), G2TvAll.tvS 90 (by decide) (by decide)]
  rw [G2TvAll.tvS 91 (by decide) (by decide), G2TvAll.tvS 92 (by decide) (by decide), G2TvAll.tvS 93 (by decide) (by decide), G2TvAll.tvS 94 (by decide) (by decide), G2TvAll.tvS 95 (by decide) (by decide), G2TvAll.tvS 96 (by decide) (by decide), G2TvAll.tvS 97 (by decide) (by decide), G2TvAll.tvS 98 (by decide) (by decide), G2TvAll.tvS 99 (by decide) (by decide), G2TvAll.tvS 100 (by decide) (by decide)]
  rw [G2TvAll.tvS 101 (by decide) (by decide), G2TvAll.tvS 102 (by decide) (by decide), G2TvAll.tvS 103 (by decide) (by decide), G2TvAll.tvS 104 (by decide) (by decide), G2TvAll.tvS 105 (by decide) (by decide), G2TvAll.tvS 106 (by decide) (by decide), G2TvAll.tvS 107 (by decide) (by decide), G2TvAll.tvS 108 (by decide) (by decide), G2TvAll.tvS 109 (by decide) (by decide), G2TvAll.tvS 111 (by decide) (by decide)]
  rw [G2TvAll.tvS 112 (by decide) (by decide), G2TvAll.tvS 113 (by decide) (by decide), G2TvAll.tvS 114 (by decide) (by decide), G2TvAll.tvS 116 (by decide) (by decide), G2TvAll.tvS 117 (by decide) (by decide), G2TvAll.tvS 119 (by decide) (by decide), G2TvAll.tvS 120 (by decide) (by decide), G2TvAll.tvS 121 (by decide) (by decide), G2TvAll.tvS 123 (by decide) (by decide), G2TvAll.tvS 125 (by decide) (by decide)]
  rw [G2TvAll.tvS 126 (by decide) (by decide), G2TvAll.tvS 128 (by decide) (by decide), G2TvAll.tvS 129 (by decide) (by decide), G2TvAll.tvS 131 (by decide) (by decide), G2TvAll.tvS 133 (by decide) (by decide), G2TvAll.tvS 135 (by decide) (by decide), G2TvAll.tvS 136 (by decide) (by decide), G2TvAll.tvS 138 (by decide) (by decide), G2TvAll.tvS 140 (by decide) (by decide), G2TvAll.tvS 142 (by decide) (by decide)]
  rw [G2TvAll.tvS 144 (by decide) (by decide), G2TvAll.tvS 147 (by decide) (by decide), G2TvAll.tvS 149 (by decide) (by decide), G2TvAll.tvS 151 (by decide) (by decide), G2TvAll.tvS 153 (by decide) (by decide), G2TvAll.tvS 156 (by decide) (by decide), G2TvAll.tvS 158 (by decide) (by decide), G2TvAll.tvS 161 (by decide) (by decide), G2TvAll.tvS 163 (by decide) (by decide), G2TvAll.tvS 166 (by decide) (by decide)]
  rw [G2TvAll.tvS 169 (by decide) (by decide), G2TvAll.tvS 172 (by decide) (by decide), G2TvAll.tvS 175 (by decide) (by decide), G2TvAll.tvS 178 (by decide) (by decide), G2TvAll.tvS 181 (by decide) (by decide), G2TvAll.tvS 185 (by decide) (by decide), G2TvAll.tvS 188 (by decide) (by decide), G2TvAll.tvS 192 (by decide) (by decide), G2TvAll.tvS 196 (by decide) (by decide), G2TvAll.tvS 200 (by decide) (by decide)]
  rw [G2TvAll.tvS 204 (by decide) (by decide), G2TvAll.tvS 208 (by decide) (by decide), G2TvAll.tvS 212 (by decide) (by decide), G2TvAll.tvS 217 (by decide) (by decide), G2TvAll.tvS 222 (by decide) (by decide), G2TvAll.tvS 227 (by decide) (by decide), G2TvAll.tvS 232 (by decide) (by decide), G2TvAll.tvS 238 (by decide) (by decide), G2TvAll.tvS 243 (by decide) (by decide), G2TvAll.tvS 250 (by decide) (by decide)]
  rw [G2TvAll.tvS 256 (by decide) (by decide), G2TvAll.tvS 263 (by decide) (by decide), G2TvAll.tvS 270 (by decide) (by decide), G2TvAll.tvS 277 (by decide) (by decide), G2TvAll.tvS 285 (by decide) (by decide), G2TvAll.tvS 294 (by decide) (by decide), G2TvAll.tvS 303 (by decide) (by decide), G2TvAll.tvS 312 (by decide) (by decide), G2TvAll.tvS 322 (by decide) (by decide), G2TvAll.tvS 333 (by decide) (by decide)]
  rw [G2TvAll.tvS 344 (by decide) (by decide), G2TvAll.tvS 357 (by decide) (by decide), G2TvAll.tvS 370 (by decide) (by decide), G2TvAll.tvS 384 (by decide) (by decide), G2TvAll.tvS 400 (by decide) (by decide), G2TvAll.tvS 416 (by decide) (by decide), G2TvAll.tvS 434 (by decide) (by decide), G2TvAll.tvS 454 (by decide) (by decide), G2TvAll.tvS 476 (by decide) (by decide), G2TvAll.tvS 500 (by decide) (by decide)]
  rw [G2TvAll.tvS 526 (by decide) (by decide), G2TvAll.tvS 555 (by decide) (by decide), G2TvAll.tvS 588 (by decide) (by decide), G2TvAll.tvS 625 (by decide) (by decide), G2TvAll.tvS 666 (by decide) (by decide), G2TvAll.tvS 714 (by decide) (by decide), G2TvAll.tvS 769 (by decide) (by decide), G2TvAll.tvS 833 (by decide) (by decide), G2TvAll.tvS 909 (by decide) (by decide), G2TvAll.tvS 1000 (by decide) (by decide)]
  rw [G2TvAll.tvS 1111 (by decide) (by decide), G2TvAll.tvS 1250 (by decide) (by decide), G2TvAll.tvS 1428 (by decide) (by decide), G2TvAll.tvS 1666 (by decide) (by decide), G2TvAll.tvS 2000 (by decide) (by decide), G2TvAll.tvS 2500 (by decide) (by decide), G2TvAll.tvS 3333 (by decide) (by decide), G2TvAll.tvS 5000 (by decide) (by decide), G2TvAll.tvS 10000 (by decide) (by decide)]
  rw [G2TvAll.sm_1, G2TvAll.sm_2, G2TvAll.sm_3, G2TvAll.sm_4, G2TvAll.sm_5, G2TvAll.sm_6, G2TvAll.sm_7, G2TvAll.sm_8, G2TvAll.sm_9, G2TvAll.sm_10, G2TvAll.sm_11, G2TvAll.sm_12, G2TvAll.sm_13, G2TvAll.sm_14, G2TvAll.sm_15, G2TvAll.sm_16, G2TvAll.sm_17, G2TvAll.sm_18, G2TvAll.sm_19, G2TvAll.sm_20]
  rw [G2TvAll.sm_21, G2TvAll.sm_22, G2TvAll.sm_23, G2TvAll.sm_24, G2TvAll.sm_25, G2TvAll.sm_26, G2TvAll.sm_27, G2TvAll.sm_28, G2TvAll.sm_29, G2TvAll.sm_30, G2TvAll.sm_31, G2TvAll.sm_32, G2TvAll.sm_33, G2TvAll.sm_34, G2TvAll.sm_35, G2TvAll.sm_36, G2TvAll.sm_37, G2TvAll.sm_38, G2TvAll.sm_39, G2TvAll.sm_40]
  rw [G2TvAll.sm_41, G2TvAll.sm_42, G2TvAll.sm_43, G2TvAll.sm_44, G2TvAll.sm_45, G2TvAll.sm_46, G2TvAll.sm_47, G2TvAll.sm_48, G2TvAll.sm_49, G2TvAll.sm_50, G2TvAll.sm_51, G2TvAll.sm_52, G2TvAll.sm_53, G2TvAll.sm_54, G2TvAll.sm_55, G2TvAll.sm_56, G2TvAll.sm_57, G2TvAll.sm_58, G2TvAll.sm_59, G2TvAll.sm_60]
  rw [G2TvAll.sm_61, G2TvAll.sm_62, G2TvAll.sm_63, G2TvAll.sm_64, G2TvAll.sm_65, G2TvAll.sm_66, G2TvAll.sm_67, G2TvAll.sm_68, G2TvAll.sm_69, G2TvAll.sm_70, G2TvAll.sm_71, G2TvAll.sm_72, G2TvAll.sm_73, G2TvAll.sm_74, G2TvAll.sm_75, G2TvAll.sm_76, G2TvAll.sm_77, G2TvAll.sm_78, G2TvAll.sm_79, G2TvAll.sm_80]
  rw [G2TvAll.sm_81, G2TvAll.sm_82, G2TvAll.sm_83, G2TvAll.sm_84, G2TvAll.sm_85, G2TvAll.sm_86, G2TvAll.sm_87, G2TvAll.sm_88, G2TvAll.sm_89, G2TvAll.sm_90, G2TvAll.sm_91, G2TvAll.sm_92, G2TvAll.sm_93, G2TvAll.sm_94, G2TvAll.sm_95, G2TvAll.sm_96, G2TvAll.sm_97, G2TvAll.sm_98, G2TvAll.sm_99, G2TvAll.sm_100]
  rw [G2TvAll.sm_101, G2TvAll.sm_102, G2TvAll.sm_103, G2TvAll.sm_104, G2TvAll.sm_105, G2TvAll.sm_106, G2TvAll.sm_107, G2TvAll.sm_108, G2TvAll.sm_109, G2TvAll.sm_111, G2TvAll.sm_112, G2TvAll.sm_113, G2TvAll.sm_114, G2TvAll.sm_116, G2TvAll.sm_117, G2TvAll.sm_119, G2TvAll.sm_120, G2TvAll.sm_121, G2TvAll.sm_123, G2TvAll.sm_125]
  rw [G2TvAll.sm_126, G2TvAll.sm_128, G2TvAll.sm_129, G2TvAll.sm_131, G2TvAll.sm_133, G2TvAll.sm_135, G2TvAll.sm_136, G2TvAll.sm_138, G2TvAll.sm_140, G2TvAll.sm_142, G2TvAll.sm_144, G2TvAll.sm_147, G2TvAll.sm_149, G2TvAll.sm_151, G2TvAll.sm_153, G2TvAll.sm_156, G2TvAll.sm_158, G2TvAll.sm_161, G2TvAll.sm_163, G2TvAll.sm_166]
  rw [G2TvAll.sm_169, G2TvAll.sm_172, G2TvAll.sm_175, G2TvAll.sm_178, G2TvAll.sm_181, G2TvAll.sm_185, G2TvAll.sm_188, G2TvAll.sm_192, G2TvAll.sm_196, G2TvAll.sm_200, G2TvAll.sm_204, G2TvAll.sm_208, G2TvAll.sm_212, G2TvAll.sm_217, G2TvAll.sm_222, G2TvAll.sm_227, G2TvAll.sm_232, G2TvAll.sm_238, G2TvAll.sm_243, G2TvAll.sm_250]
  rw [G2TvAll.sm_256, G2TvAll.sm_263, G2TvAll.sm_270, G2TvAll.sm_277, G2TvAll.sm_285, G2TvAll.sm_294, G2TvAll.sm_303, G2TvAll.sm_312, G2TvAll.sm_322, G2TvAll.sm_333, G2TvAll.sm_344, G2TvAll.sm_357, G2TvAll.sm_370, G2TvAll.sm_384, G2TvAll.sm_400, G2TvAll.sm_416, G2TvAll.sm_434, G2TvAll.sm_454, G2TvAll.sm_476, G2TvAll.sm_500]
  rw [G2TvAll.sm_526, G2TvAll.sm_555, G2TvAll.sm_588, G2TvAll.sm_625, G2TvAll.sm_666, G2TvAll.sm_714, G2TvAll.sm_769, G2TvAll.sm_833, G2TvAll.sm_909, G2TvAll.sm_1000, G2TvAll.sm_1111, G2TvAll.sm_1250, G2TvAll.sm_1428, G2TvAll.sm_1666, G2TvAll.sm_2000, G2TvAll.sm_2500, G2TvAll.sm_3333, G2TvAll.sm_5000, G2TvAll.sm_10000]
  exact G2TvAll.hval
