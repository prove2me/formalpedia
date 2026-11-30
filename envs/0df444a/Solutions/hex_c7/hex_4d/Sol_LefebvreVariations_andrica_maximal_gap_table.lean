-- Prove2me | solution 1 for LefebvreVariations.andrica_maximal_gap_table
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T15:33:08.734954+00:00
-- url     : https://prove2.me/submissions/057bede4-db48-4689-874f-bac1d79887f2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.NumberTheory.PrimeCounting
import Theorems.hex_40.hex_5d.Thm_LefebvreVariations_andrica_maximal_gap_table_mid
import Theorems.hex_d3.hex_b2.Thm_LefebvreVariations_andrica_maximal_gap_table_above_4e18

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AndricaGapSmall

def chain : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
  31, 37, 43, 47, 53, 59, 61, 67, 73, 79,
  83, 89, 101, 113, 127, 139, 151, 167, 181, 197,
  211, 227, 241, 257, 271, 283, 293, 307, 317, 331,
  347, 359, 373, 389, 401, 409, 421, 433, 449, 463,
  479, 491, 503, 509, 523, 541, 557, 571, 587, 601,
  619, 631, 647, 661, 677, 691, 709, 727, 743, 761,
  773, 787, 797, 811, 829, 839, 857, 863, 881, 887,
  907, 919, 937, 953, 971, 991, 1009, 1021, 1039, 1051,
  1069, 1087, 1103, 1123, 1129, 1153, 1181, 1213, 1237, 1259,
  1291, 1321, 1327, 1361, 1381, 1409, 1439, 1471, 1499, 1531,
  1559, 1583, 1613, 1637, 1669, 1699, 1733, 1759, 1789, 1823,
  1847, 1879, 1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099,
  2131, 2161, 2179, 2213, 2243, 2273, 2297, 2311, 2341, 2371,
  2399, 2423, 2447, 2477, 2503, 2531, 2557, 2591, 2621, 2647,
  2677, 2711, 2741, 2767, 2801, 2833, 2861, 2887, 2917, 2939,
  2971, 3001, 3023, 3049, 3083, 3109, 3137, 3169, 3203, 3229,
  3259, 3271, 3301, 3331, 3361, 3391, 3413, 3433, 3467, 3499,
  3533, 3559, 3593, 3623, 3643, 3677, 3709, 3739, 3769, 3803,
  3833, 3863, 3889, 3923, 3947, 3967, 4001, 4027, 4057, 4091,
  4111, 4139, 4159, 4177, 4211, 4243, 4273, 4297, 4327, 4357,
  4391, 4423, 4457, 4483, 4517, 4549, 4583, 4603, 4637, 4663,
  4691, 4723, 4751, 4783, 4817, 4831, 4861, 4889, 4919, 4951,
  4973, 5003, 5023, 5051, 5081, 5113, 5147, 5179, 5209, 5237,
  5261, 5281, 5309, 5333, 5351, 5381, 5413, 5443, 5477, 5507,
  5531, 5563, 5591, 5623, 5657, 5689, 5717, 5749, 5783, 5813,
  5843, 5869, 5903, 5927, 5953, 5987, 6011, 6043, 6073, 6101,
  6133, 6163, 6197, 6229, 6263, 6287, 6317, 6343, 6373, 6397,
  6427, 6451, 6481, 6491, 6521, 6553, 6581, 6607, 6637, 6661,
  6691, 6719, 6737, 6763, 6793, 6827, 6857, 6883, 6917, 6949,
  6983, 7013, 7043, 7069, 7103, 7129, 7159, 7193, 7219, 7253,
  7283, 7309, 7333, 7351, 7369, 7393, 7417, 7451, 7481, 7507,
  7541, 7573, 7607, 7639, 7673, 7703, 7727, 7759, 7793, 7823,
  7853, 7883, 7907, 7937, 7963, 7993, 8017, 8039, 8069, 8101,
  8123, 8147, 8179, 8209, 8243, 8273, 8297, 8329, 8363, 8389,
  8423, 8447, 8467, 8501, 8527, 8543, 8573, 8599, 8629, 8663,
  8693, 8719, 8753, 8783, 8807, 8839, 8867, 8893, 8923, 8951,
  8971, 9001, 9029, 9059, 9091, 9109, 9137, 9161, 9187, 9221,
  9241, 9257, 9283, 9311, 9343, 9377, 9403, 9437, 9467, 9497,
  9521, 9551, 9587, 9629, 9661, 9697, 9739, 9781, 9817, 9859,
  9901, 9941, 9973, 10009, 10039, 10079, 10111, 10151, 10193, 10223,
  10259, 10301, 10343, 10369, 10399, 10433, 10463, 10501, 10531, 10567,
  10607, 10639, 10667, 10709, 10739, 10781, 10799, 10837, 10867, 10909,
  10949, 10987, 11027, 11069, 11093, 11131, 11173, 11213, 11251, 11287,
  11329, 11369, 11411, 11447, 11489, 11527, 11551, 11593, 11633, 11657,
  11699, 11731, 11743, 11783, 11821, 11863, 11903, 11941, 11981, 12011,
  12049, 12073, 12113, 12149, 12163, 12203, 12241, 12281, 12323, 12347,
  12379, 12421, 12457, 12497, 12539, 12577, 12619, 12659, 12697, 12739,
  12781, 12823, 12853, 12893, 12923, 12959, 13001, 13043, 13063, 13103,
  13127, 13163, 13187, 13229, 13267, 13309, 13339, 13381, 13421, 13463,
  13499, 13537, 13577, 13619, 13649, 13691, 13729, 13763, 13799, 13841,
  13883, 13921, 13963, 13999, 14033, 14071, 14107, 14149, 14177, 14207,
  14249, 14281, 14323, 14347, 14389, 14431, 14461, 14503, 14543, 14563,
  14593, 14633, 14669, 14699, 14741, 14783, 14821, 14851, 14891, 14929,
  14969, 14983, 15017, 15053, 15091, 15131, 15173, 15199, 15241, 15277,
  15319, 15361, 15401, 15443, 15473, 15511, 15551, 15583, 15619, 15661,
  15683, 15733, 15773, 15823, 15859, 15907, 15937, 15973, 16007, 16057,
  16103, 16141, 16189, 16231, 16273, 16319, 16369, 16417, 16453, 16493,
  16529, 16573, 16619, 16661, 16703, 16747, 16787, 16831, 16879, 16927,
  16963, 17011, 17053, 17099, 17137, 17183, 17231, 17257, 17299, 17341,
  17389, 17431, 17477, 17519, 17569, 17609, 17659, 17707, 17749, 17791,
  17839, 17881, 17929, 17977, 18013, 18061, 18097, 18143, 18191, 18233,
  18269, 18313, 18353, 18401, 18451, 18493, 18541, 18587, 18637, 18679,
  18719, 18757, 18803, 18839, 18869, 18919, 18959, 19009, 19051, 19087,
  19121, 19163, 19213, 19259, 19309, 19333, 19381, 19429, 19477, 19507,
  19553, 19603, 19609, 19661, 19727, 19793, 19861, 19927, 19997, 20063,
  20129, 20183, 20249, 20297, 20359, 20411, 20479, 20549, 20611, 20681,
  20749, 20809, 20879, 20947, 21017, 21067, 21121, 21191, 21247, 21317,
  21383, 21433, 21503, 21569, 21617, 21683, 21751, 21821, 21881, 21943,
  22013, 22079, 22147, 22193, 22259, 22307, 22369, 22433, 22501, 22571,
  22639, 22709, 22777, 22817, 22877, 22943, 23011, 23081, 23143, 23209,
  23279, 23339, 23399, 23459, 23509, 23567, 23633, 23689, 23753, 23819,
  23887, 23957, 24023, 24091, 24151, 24203, 24251, 24317, 24379, 24443,
  24509, 24571, 24631, 24697, 24767, 24821, 24889, 24953, 25013, 25073,
  25127, 25189, 25253, 25321, 25391, 25457, 25523, 25589, 25657, 25717,
  25771, 25841, 25903, 25969, 26029, 26099, 26161, 26227, 26297, 26357,
  26423, 26489, 26557, 26627, 26693, 26759, 26821, 26891, 26959, 27017,
  27077, 27143, 27211, 27281, 27337, 27407, 27457, 27527, 27583, 27653,
  27701, 27767, 27827, 27893, 27961, 28031, 28099, 28163, 28229, 28297,
  28351, 28411, 28477, 28547, 28607, 28669, 28729, 28793, 28859, 28927,
  28979, 29033, 29101, 29167, 29231, 29297, 29363, 29429, 29483, 29537,
  29599, 29669, 29723, 29789, 29851, 29921, 29989, 30059, 30119, 30187,
  30253, 30323, 30391, 30449, 30517, 30577, 30643, 30713, 30781, 30851,
  30911, 30977, 31039, 31091, 31159, 31223, 31277, 31337, 31397, 31481,
  31547, 31627, 31699, 31771, 31849, 31907, 31991, 32069, 32143, 32213,
  32297, 32381, 32443, 32507, 32587, 32653, 32719, 32803, 32887, 32971,
  33053, 33119, 33203, 33287, 33359, 33427, 33503, 33587, 33647, 33721,
  33797, 33871, 33941, 34019, 34061, 34141, 34217, 34301, 34381, 34457,
  34537, 34613, 34693, 34763, 34847, 34919, 34981, 35059, 35141, 35221,
  35291, 35363, 35447, 35531, 35603, 35677, 35759, 35839, 35923, 36007,
  36083, 36161, 36241, 36319, 36389, 36473, 36551, 36629, 36713, 36793,
  36877, 36947, 37021, 37097, 37181, 37253, 37337, 37409, 37493, 37573,
  37657, 37717, 37799, 37879, 37963, 38047, 38119, 38201, 38281, 38351,
  38431, 38501, 38569, 38653, 38737, 38821, 38903, 38977, 39047, 39119,
  39199, 39251, 39323, 39397, 39461, 39541, 39623, 39703, 39779, 39863,
  39937, 40013, 40093, 40177, 40253, 40289, 40361, 40433, 40507, 40591,
  40639, 40709, 40787, 40867, 40949, 41023, 41081, 41161, 41243, 41299,
  41381, 41453, 41521, 41603, 41687, 41771, 41851, 41927, 41999, 42083,
  42157, 42239, 42323, 42407, 42491, 42571, 42649, 42727, 42797, 42863,
  42943, 43019, 43103, 43177, 43261, 43331, 43411, 43487, 43543, 43627,
  43711, 43793, 43867, 43951, 44029, 44111, 44189, 44273, 44357, 44417,
  44501, 44579, 44657, 44741, 44819, 44893, 44971, 45053, 45137, 45197,
  45281, 45361, 45439, 45523, 45599, 45677, 45757, 45841, 45893, 45971,
  46051, 46133, 46199, 46279, 46351, 46411, 46489, 46573, 46649, 46727,
  46811, 46889, 46957, 47041, 47123, 47207, 47287, 47363, 47441, 47521,
  47599, 47681, 47743, 47819, 47903, 47981, 48049, 48131, 48197, 48281,
  48353, 48437, 48497, 48571, 48649, 48733, 48817, 48889, 48973, 49057,
  49139, 49223, 49307, 49391, 49463, 49547, 49627, 49711, 49789, 49871,
  49943, 50023, 50101, 50177, 50261, 50341, 50423, 50503, 50587, 50671,
  50753, 50833, 50909, 50993, 51071, 51151, 51229, 51307, 51383, 51461,
  51539, 51613, 51691, 51769, 51853, 51929, 52009, 52081, 52163, 52237,
  52321, 52391, 52457, 52541, 52609, 52691, 52769, 52837, 52919, 53003,
  53087, 53171, 53239, 53323, 53407, 53479, 53551, 53633, 53717, 53791,
  53861, 53939, 54013, 54091, 54167, 54251, 54331, 54413, 54497, 54581,
  54647, 54727, 54799, 54881, 54959, 55021, 55103, 55171, 55249, 55333,
  55411, 55487, 55547, 55631, 55711, 55793, 55871, 55949, 56009, 56093,
  56171, 56249, 56333, 56417, 56501, 56569, 56633, 56713, 56783, 56857,
  56941, 56999, 57077, 57149, 57223, 57301, 57383, 57467, 57529, 57601,
  57679, 57751, 57829, 57901, 57977, 58061, 58129, 58211, 58271, 58337,
  58417, 58481, 58549, 58631, 58711, 58789, 58831, 58913, 58997, 59077,
  59159, 59243, 59281, 59359, 59443, 59513, 59581, 59663, 59747, 59809,
  59887, 59971, 60041, 60107, 60169, 60251, 60331, 60413, 60497, 60539,
  60623, 60703, 60779, 60859, 60943, 61027, 61099, 61169, 61253, 61333,
  61417, 61493, 61561, 61643, 61723, 61781, 61861, 61933, 62017, 62099,
  62171, 62233, 62311, 62383, 62467, 62549, 62633, 62701, 62773, 62851,
  62929, 62989, 63073, 63149, 63211, 63281, 63361, 63443, 63527, 63611,
  63691, 63773, 63857, 63929, 64013, 64091, 64171, 64237, 64319, 64403,
  64483, 64567, 64633, 64717, 64793, 64877, 64951, 65033, 65111, 65183,
  65267, 65327, 65407, 65479, 65563, 65647, 65731, 65809, 65881, 65963,
  66047, 66109, 66191, 66271, 66347, 66431, 66509, 66593, 66653, 66733,
  66809, 66889, 66973, 67057, 67141, 67219, 67289, 67369, 67453, 67537,
  67619, 67699, 67783, 67867, 67943, 68023, 68099, 68171, 68239, 68311,
  68389, 68473, 68543, 68611, 68687, 68771, 68821, 68903, 68963, 69031,
  69109, 69193, 69263, 69341, 69403, 69481, 69557, 69623, 69697, 69779,
  69859, 69941, 70019, 70099, 70183, 70249, 70327, 70393, 70459, 70537,
  70621, 70687, 70769, 70853, 70937, 71011, 71089, 71171, 71249, 71333,
  71413, 71483, 71563, 71647, 71719, 71789, 71867, 71947, 72031, 72109,
  72173, 72253, 72337, 72421, 72503, 72577, 72661, 72739, 72823, 72907,
  72977, 73061, 73141, 73189, 73259, 73331, 73387, 73471, 73553, 73637,
  73721, 73783, 73867, 73951, 74027, 74101, 74177, 74257, 74323, 74383,
  74453, 74531, 74611, 74687, 74771, 74843, 74923, 74959, 75041, 75109,
  75193, 75277, 75353, 75437, 75521, 75583, 75659, 75743, 75821, 75883,
  75967, 76039, 76123, 76207, 76289, 76369, 76441, 76519, 76603, 76679,
  76757, 76837, 76919, 77003, 77081, 77153, 77237, 77317, 77383, 77447,
  77527, 77611, 77689, 77773, 77849, 77933, 78017, 78101, 78179, 78259,
  78341, 78401, 78479, 78553, 78623, 78707, 78791, 78857, 78941, 78989,
  79063, 79147, 79231, 79309, 79393, 79451, 79531, 79613, 79697, 79777,
  79861, 79943, 80021, 80077, 80153, 80233, 80317, 80387, 80471, 80537,
  80621, 80701, 80783, 80863, 80933, 81017, 81101, 81181, 81239, 81307,
  81373, 81457, 81533, 81611, 81689, 81773, 81853, 81937, 82021, 82073,
  82153, 82237, 82307, 82387, 82471, 82549, 82633, 82699, 82781, 82847,
  82913, 82997, 83077, 83137, 83221, 83299, 83383, 83459, 83537, 83621,
  83701, 83777, 83857, 83939, 84017, 84089, 84163, 84247, 84319, 84401,
  84481, 84559, 84631, 84713, 84793, 84871, 84947, 85027, 85109, 85193,
  85259, 85333, 85411, 85487, 85571, 85643, 85717, 85793, 85853, 85933,
  86017, 86083, 86161, 86243, 86323, 86399, 86477, 86561, 86629, 86711,
  86783, 86861, 86939, 87013, 87083, 87151, 87223, 87299, 87383, 87443,
  87523, 87589, 87671, 87751, 87833, 87917, 88001, 88079, 88129, 88211,
  88289, 88339, 88423, 88499, 88547, 88609, 88681, 88747, 88819, 88903,
  88969, 89051, 89123, 89203, 89273, 89329, 89413, 89491, 89567, 89633,
  89689, 89767, 89849, 89923, 90007, 90089, 90173, 90247, 90313, 90397,
  90481, 90547, 90631, 90709, 90793, 90863, 90947, 91019, 91099, 91183,
  91253, 91331, 91411, 91493, 91577, 91639, 91711, 91781, 91841, 91921,
  92003, 92083, 92153, 92237, 92317, 92401, 92479, 92557, 92641, 92723,
  92801, 92867, 92951, 93001, 93083, 93151, 93229, 93307, 93383, 93463,
  93529, 93607, 93683, 93763, 93827, 93911, 93983, 94063, 94121, 94201,
  94273, 94351, 94433, 94513, 94597, 94651, 94727, 94811, 94889, 94961,
  95027, 95111, 95191, 95273, 95339, 95419, 95483, 95561, 95633, 95717,
  95801, 95881, 95959, 96043, 96097, 96181, 96263, 96337, 96419, 96497,
  96581, 96661, 96739, 96823, 96907, 96989, 97073, 97157, 97241, 97303,
  97387, 97463, 97547, 97613, 97687, 97771, 97849, 97931, 98011, 98081,
  98143, 98227, 98299, 98377, 98459, 98543, 98627, 98711, 98779, 98849,
  98929, 99013, 99089, 99173, 99257, 99317, 99401, 99469, 99551, 99623,
  99707, 99787, 99871, 99929, 100003,
]

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]

def td (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p => decide (n % p ≠ 0 ∨ p = n))

theorem smallPrimes_prime : smallPrimes.all Nat.Prime = true := by decide

theorem smallPrimes_complete_aux :
    ∀ p ∈ Finset.range 318, Nat.Prime p → p ∈ smallPrimes := by decide

theorem smallPrimes_complete {p : ℕ} (hp : Nat.Prime p) (hp317 : p ≤ 317) : p ∈ smallPrimes :=
  smallPrimes_complete_aux p (Finset.mem_range.mpr (by omega)) hp

theorem td_sound {n : ℕ} (h : td n = true) (hn : n < 318 ^ 2) : Nat.Prime n := by
  have h2 : 2 ≤ n := by
    have := (Bool.and_eq_true_iff.mp h).1
    simpa using this
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  have hp : Nat.Prime (Nat.minFac n) := Nat.minFac_prime hn1
  have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hsq : (Nat.minFac n) ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : Nat.minFac n < 318 := by
    by_contra hge
    have hge' : 318 ≤ Nat.minFac n := by omega
    have : 318 ^ 2 ≤ (Nat.minFac n) ^ 2 := Nat.pow_le_pow_left hge' 2
    omega
  have hmem : Nat.minFac n ∈ smallPrimes := smallPrimes_complete hp (by omega)
  have hall := (Bool.and_eq_true_iff.mp h).2
  have htest := List.all_eq_true.mp hall (Nat.minFac n) hmem
  rw [decide_eq_true_eq] at htest
  have hmod : n % Nat.minFac n = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have heq : Nat.minFac n = n := by
    rcases htest with hne | heq
    · exact absurd hmod hne
    · exact heq
  have hminlt : Nat.minFac n < n := (Nat.not_prime_iff_minFac_lt h2).mp hnp
  omega

theorem chain_all_td : chain.all td = true := by decide

theorem chain_le : chain.all (fun q => decide (q ≤ 100003)) = true := by decide

theorem mem_chain_prime {q : ℕ} (hq : q ∈ chain) : Nat.Prime q := by
  have hqtd : td q = true := List.all_eq_true.mp chain_all_td q hq
  have hle : q ≤ 100003 := by
    have := List.all_eq_true.mp chain_le q hq
    simpa using this
  exact td_sound hqtd (by omega)

def chainOK (g N : ℕ) : List ℕ → Bool
  | [] => false
  | [a] => decide (N < a)
  | a :: b :: rest => decide (b - a < g) && chainOK g N (b :: rest)

theorem chainOK_cover (g N : ℕ) :
    ∀ (l : List ℕ) (a : ℕ), chainOK g N (a :: l) = true → ∀ p, a ≤ p → p ≤ N →
      ∃ x y, x ≤ p ∧ p < y ∧ y ∈ l ∧ y - x < g := by
  intro l
  induction l with
  | nil =>
    intro a h p hap hpN
    simp only [chainOK, decide_eq_true_eq] at h
    omega
  | cons b rest ih =>
    intro a h p hap hpN
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hpb : p < b
    · exact ⟨a, b, hap, hpb, List.mem_cons_self, h.1⟩
    · obtain ⟨x, y, h1, h2, h3, h4⟩ := ih b h.2 p (by omega) hpN
      exact ⟨x, y, h1, h2, List.mem_cons_of_mem b h3, h4⟩

theorem nth_succ_le {n y : ℕ} (hy : y.Prime) (hlt : Nat.nth Nat.Prime n < y) :
    Nat.nth Nat.Prime (n + 1) ≤ y := by
  have hc := Nat.nth_count hy
  rw [← hc] at hlt ⊢
  rw [Nat.nth_lt_nth Nat.infinite_setOfPred_prime] at hlt
  exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hlt

theorem row_0 : ∀ n : ℕ, Nat.nth Nat.Prime n < 2 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 1 := by
  intro n hn
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  omega

theorem row_1 : ∀ n : ℕ, Nat.nth Nat.Prime n < 3 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 2 := by
  intro n hn
  have hck : chainOK 2 (3 - 1) (2 :: (chain.take 2).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 2 (3 - 1) (chain.take 2).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_2 : ∀ n : ℕ, Nat.nth Nat.Prime n < 7 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 4 := by
  intro n hn
  have hck : chainOK 4 (7 - 1) (2 :: (chain.take 4).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 4 (7 - 1) (chain.take 4).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_3 : ∀ n : ℕ, Nat.nth Nat.Prime n < 23 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 6 := by
  intro n hn
  have hck : chainOK 6 (23 - 1) (2 :: (chain.take 9).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 6 (23 - 1) (chain.take 9).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_4 : ∀ n : ℕ, Nat.nth Nat.Prime n < 89 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 8 := by
  intro n hn
  have hck : chainOK 8 (89 - 1) (2 :: (chain.take 22).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 8 (89 - 1) (chain.take 22).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_5 : ∀ n : ℕ, Nat.nth Nat.Prime n < 113 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 14 := by
  intro n hn
  have hck : chainOK 14 (113 - 1) (2 :: (chain.take 24).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 14 (113 - 1) (chain.take 24).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_6 : ∀ n : ℕ, Nat.nth Nat.Prime n < 523 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 18 := by
  intro n hn
  have hck : chainOK 18 (523 - 1) (2 :: (chain.take 55).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 18 (523 - 1) (chain.take 55).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_7 : ∀ n : ℕ, Nat.nth Nat.Prime n < 887 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 20 := by
  intro n hn
  have hck : chainOK 20 (887 - 1) (2 :: (chain.take 80).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 20 (887 - 1) (chain.take 80).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_8 : ∀ n : ℕ, Nat.nth Nat.Prime n < 1129 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 22 := by
  intro n hn
  have hck : chainOK 22 (1129 - 1) (2 :: (chain.take 95).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 22 (1129 - 1) (chain.take 95).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_9 : ∀ n : ℕ, Nat.nth Nat.Prime n < 1327 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 34 := by
  intro n hn
  have hck : chainOK 34 (1327 - 1) (2 :: (chain.take 103).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 34 (1327 - 1) (chain.take 103).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_10 : ∀ n : ℕ, Nat.nth Nat.Prime n < 9551 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 36 := by
  intro n hn
  have hck : chainOK 36 (9551 - 1) (2 :: (chain.take 392).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 36 (9551 - 1) (chain.take 392).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_11 : ∀ n : ℕ, Nat.nth Nat.Prime n < 15683 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 44 := by
  intro n hn
  have hck : chainOK 44 (15683 - 1) (2 :: (chain.take 561).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 44 (15683 - 1) (chain.take 561).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_12 : ∀ n : ℕ, Nat.nth Nat.Prime n < 19609 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 52 := by
  intro n hn
  have hck : chainOK 52 (19609 - 1) (2 :: (chain.take 653).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 52 (19609 - 1) (chain.take 653).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

theorem row_13 : ∀ n : ℕ, Nat.nth Nat.Prime n < 31397 →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < 72 := by
  intro n hn
  have hck : chainOK 72 (31397 - 1) (2 :: (chain.take 839).tail) = true := by decide
  have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  obtain ⟨x, y, hx, hy, hmem, hxy⟩ := chainOK_cover 72 (31397 - 1) (chain.take 839).tail 2 hck (Nat.nth Nat.Prime n) h2 (by omega)
  have hy_chain : y ∈ chain := List.mem_of_mem_take (List.mem_of_mem_tail hmem)
  have hyprime : Nat.Prime y := mem_chain_prime hy_chain
  have hle : Nat.nth Nat.Prime (n + 1) ≤ y := nth_succ_le hyprime hy
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))
  have hgap : Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ y - x := by omega
  exact lt_of_le_of_lt hgap hxy

end AndricaGapSmall

namespace LefebvreVariations

def smallTable : List (ℕ × ℕ) := [
    (2, 1),
    (3, 2),
    (7, 4),
    (23, 6),
    (89, 8),
    (113, 14),
    (523, 18),
    (887, 20),
    (1129, 22),
    (1327, 34),
    (9551, 36),
    (15683, 44),
    (19609, 52),
    (31397, 72)]

def midTable : List (ℕ × ℕ) := [
    (155921, 86),
    (360653, 96),
    (370261, 112),
    (492113, 114),
    (1349533, 118),
    (1357201, 132),
    (2010733, 148),
    (4652353, 154),
    (17051707, 180),
    (20831323, 210),
    (47326693, 220),
    (122164747, 222),
    (189695659, 234),
    (191912783, 248),
    (387096133, 250),
    (436273009, 282),
    (1294268491, 288),
    (1453168141, 292),
    (2300942549, 320),
    (3842610773, 336),
    (4302407359, 354),
    (10726904659, 382),
    (20678048297, 384),
    (22367084959, 394),
    (25056082087, 456),
    (42652618343, 464),
    (127976334671, 468),
    (182226896239, 474),
    (241160624143, 486),
    (297501075799, 490),
    (303371455241, 500),
    (304599508537, 514),
    (416608695821, 516),
    (461690510011, 532),
    (614487453523, 534),
    (738832927927, 540),
    (1346294310749, 582),
    (1408695493609, 588),
    (1968188556461, 602),
    (2614941710599, 652),
    (7177162611713, 674),
    (13829048559701, 716),
    (19581334192423, 766),
    (42842283925351, 778),
    (90874329411493, 804),
    (171231342420521, 806),
    (218209405436543, 906),
    (1189459969825483, 916),
    (1686994940955803, 924),
    (1693182318746371, 1132),
    (43841547845541059, 1184),
    (55350776431903243, 1198),
    (80873624627234849, 1220),
    (203986478517455989, 1224),
    (218034721194214273, 1248),
    (305405826521087869, 1272),
    (352521223451364323, 1328),
    (401429925999153707, 1356),
    (418032645936712127, 1370),
    (804212830686677669, 1442),
    (1425172824437699411, 1476)]

def largeTable : List (ℕ × ℕ) := [
    (5733241593241196731, 1488),
    (6787988999657777797, 1510),
    (15570628755536096243, 1526),
    (17678654157568189057, 1530),
    (18361375334787046697, 1550),
    (18361375334787046698, 1551)]

theorem smallTable_holds :
    ∀ r ∈ smallTable, ∀ n : ℕ, Nat.nth Nat.Prime n < r.1 →
      Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  intro r hr n hn
  simp only [smallTable, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact AndricaGapSmall.row_0 n hn
  · exact AndricaGapSmall.row_1 n hn
  · exact AndricaGapSmall.row_2 n hn
  · exact AndricaGapSmall.row_3 n hn
  · exact AndricaGapSmall.row_4 n hn
  · exact AndricaGapSmall.row_5 n hn
  · exact AndricaGapSmall.row_6 n hn
  · exact AndricaGapSmall.row_7 n hn
  · exact AndricaGapSmall.row_8 n hn
  · exact AndricaGapSmall.row_9 n hn
  · exact AndricaGapSmall.row_10 n hn
  · exact AndricaGapSmall.row_11 n hn
  · exact AndricaGapSmall.row_12 n hn
  · exact AndricaGapSmall.row_13 n hn

end LefebvreVariations

theorem solution :
    ∀ r ∈ ([
    (2, 1),
    (3, 2),
    (7, 4),
    (23, 6),
    (89, 8),
    (113, 14),
    (523, 18),
    (887, 20),
    (1129, 22),
    (1327, 34),
    (9551, 36),
    (15683, 44),
    (19609, 52),
    (31397, 72),
    (155921, 86),
    (360653, 96),
    (370261, 112),
    (492113, 114),
    (1349533, 118),
    (1357201, 132),
    (2010733, 148),
    (4652353, 154),
    (17051707, 180),
    (20831323, 210),
    (47326693, 220),
    (122164747, 222),
    (189695659, 234),
    (191912783, 248),
    (387096133, 250),
    (436273009, 282),
    (1294268491, 288),
    (1453168141, 292),
    (2300942549, 320),
    (3842610773, 336),
    (4302407359, 354),
    (10726904659, 382),
    (20678048297, 384),
    (22367084959, 394),
    (25056082087, 456),
    (42652618343, 464),
    (127976334671, 468),
    (182226896239, 474),
    (241160624143, 486),
    (297501075799, 490),
    (303371455241, 500),
    (304599508537, 514),
    (416608695821, 516),
    (461690510011, 532),
    (614487453523, 534),
    (738832927927, 540),
    (1346294310749, 582),
    (1408695493609, 588),
    (1968188556461, 602),
    (2614941710599, 652),
    (7177162611713, 674),
    (13829048559701, 716),
    (19581334192423, 766),
    (42842283925351, 778),
    (90874329411493, 804),
    (171231342420521, 806),
    (218209405436543, 906),
    (1189459969825483, 916),
    (1686994940955803, 924),
    (1693182318746371, 1132),
    (43841547845541059, 1184),
    (55350776431903243, 1198),
    (80873624627234849, 1220),
    (203986478517455989, 1224),
    (218034721194214273, 1248),
    (305405826521087869, 1272),
    (352521223451364323, 1328),
    (401429925999153707, 1356),
    (418032645936712127, 1370),
    (804212830686677669, 1442),
    (1425172824437699411, 1476),
    (5733241593241196731, 1488),
    (6787988999657777797, 1510),
    (15570628755536096243, 1526),
    (17678654157568189057, 1530),
    (18361375334787046697, 1550),
    (18361375334787046698, 1551)] : List (ℕ × ℕ)),
      ∀ n : ℕ, Nat.nth Nat.Prime n < r.1 →
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  intro r hr n hn
  have hfull : ([
    (2, 1),
    (3, 2),
    (7, 4),
    (23, 6),
    (89, 8),
    (113, 14),
    (523, 18),
    (887, 20),
    (1129, 22),
    (1327, 34),
    (9551, 36),
    (15683, 44),
    (19609, 52),
    (31397, 72),
    (155921, 86),
    (360653, 96),
    (370261, 112),
    (492113, 114),
    (1349533, 118),
    (1357201, 132),
    (2010733, 148),
    (4652353, 154),
    (17051707, 180),
    (20831323, 210),
    (47326693, 220),
    (122164747, 222),
    (189695659, 234),
    (191912783, 248),
    (387096133, 250),
    (436273009, 282),
    (1294268491, 288),
    (1453168141, 292),
    (2300942549, 320),
    (3842610773, 336),
    (4302407359, 354),
    (10726904659, 382),
    (20678048297, 384),
    (22367084959, 394),
    (25056082087, 456),
    (42652618343, 464),
    (127976334671, 468),
    (182226896239, 474),
    (241160624143, 486),
    (297501075799, 490),
    (303371455241, 500),
    (304599508537, 514),
    (416608695821, 516),
    (461690510011, 532),
    (614487453523, 534),
    (738832927927, 540),
    (1346294310749, 582),
    (1408695493609, 588),
    (1968188556461, 602),
    (2614941710599, 652),
    (7177162611713, 674),
    (13829048559701, 716),
    (19581334192423, 766),
    (42842283925351, 778),
    (90874329411493, 804),
    (171231342420521, 806),
    (218209405436543, 906),
    (1189459969825483, 916),
    (1686994940955803, 924),
    (1693182318746371, 1132),
    (43841547845541059, 1184),
    (55350776431903243, 1198),
    (80873624627234849, 1220),
    (203986478517455989, 1224),
    (218034721194214273, 1248),
    (305405826521087869, 1272),
    (352521223451364323, 1328),
    (401429925999153707, 1356),
    (418032645936712127, 1370),
    (804212830686677669, 1442),
    (1425172824437699411, 1476),
    (5733241593241196731, 1488),
    (6787988999657777797, 1510),
    (15570628755536096243, 1526),
    (17678654157568189057, 1530),
    (18361375334787046697, 1550),
    (18361375334787046698, 1551)] : List (ℕ × ℕ)) =
      LefebvreVariations.smallTable ++ LefebvreVariations.midTable ++
        LefebvreVariations.largeTable := by
    decide
  rw [hfull] at hr
  rcases List.mem_append.mp hr with hsm | hlg
  · rcases List.mem_append.mp hsm with hs | hm
    · exact LefebvreVariations.smallTable_holds r hs n hn
    · exact LefebvreVariations.andrica_maximal_gap_table_mid r hm n hn
  · exact LefebvreVariations.andrica_maximal_gap_table_above_4e18 r hlg n hn
