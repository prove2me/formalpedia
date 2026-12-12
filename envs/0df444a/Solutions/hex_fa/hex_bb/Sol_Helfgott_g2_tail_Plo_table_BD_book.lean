-- Prove2me | solution 1 for Helfgott.g2_tail_Plo_table_BD_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T14:34:54.232932+00:00
-- url     : https://prove2.me/submissions/9210663c-af25-4a90-b902-ff860f1120b4

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

open TernaryGoldbach.MinorArcs.G2TailNum

namespace G2PlBD

structure RS where
  P : ℕ
  Q : ℕ
  Plo : ℕ
deriving DecidableEq, Repr

def stepR (k : ℕ) (s : RS) : RS :=
  let md := muden k
  let P := if md.1 = 1 then s.P + 10 ^ 12 / k else s.P
  let Q := if md.1 = 2 then s.Q + 10 ^ 12 / k else s.Q
  ⟨P, Q, s.Plo + termL k P Q⟩

def walkR : ℕ → ℕ → RS → RS
  | 0, _, s => s
  | f + 1, k, s => walkR f (k + 1) (stepR k s)

def prj (s : SV) : RS := ⟨s.P, s.Q, s.Plo⟩

theorem prj_stepV (k : ℕ) (s : SV) : prj (stepV k s) = stepR k (prj s) := rfl

theorem prj_walkV (f k : ℕ) (s : SV) : prj (walkV f k s) = walkR f k (prj s) := by
  induction f generalizing k s with
  | zero => rfl
  | succ f ih =>
      show prj (walkV f (k + 1) (stepV k s)) = walkR f (k + 1) (prj (stepV k s))
      exact ih (k + 1) (stepV k s)

theorem Plo_walkV (f k : ℕ) (s : SV) : (walkV f k s).Plo = (walkR f k (prj s)).Plo := by
  have h := congrArg RS.Plo (prj_walkV f k s)
  simpa [prj] using h

theorem walkR_add : ∀ (f g k : ℕ) (s : RS), walkR (f + g) k s = walkR g (k + f) (walkR f k s)
  | 0, g, k, s => by rw [Nat.zero_add]; rfl
  | f + 1, g, k, s => by
      rw [show (f + 1) + g = (f + g) + 1 from by omega]
      show walkR (f + g) (k + 1) (stepR k s)
        = walkR g (k + (f + 1)) (walkR f (k + 1) (stepR k s))
      rw [walkR_add f g (k + 1) (stepR k s)]
      rw [show (k + 1) + f = k + (f + 1) from by omega]
      try rfl

def S0 : RS := ⟨0, 0, 0⟩
def S1 : RS := ⟨2202644907852, 2198078853088, 814839027284197106691495⟩
def S2 : RS := ⟨2407667944380, 2416188800927, 814883173711799354720346⟩
def S3 : RS := ⟨2533485470299, 2533786695477, 814910504034584087892434⟩
def S4 : RS := ⟨2623402499216, 2618990629438, 814914110755325282916613⟩
def S5 : RS := ⟨2688846365892, 2690000437622, 814919631006048428482693⟩
def S6 : RS := ⟨2745441236173, 2745741524516, 814924020600730569568979⟩
def S7 : RS := ⟨2788676697451, 2794518846908, 814926811211059730823646⟩
def S8 : RS := ⟨2833569654830, 2830250099383, 814927685558784073506630⟩
def S9 : RS := ⟨2870238385949, 2865647113101, 814928956746939210528979⟩
def S10 : RS := ⟨2900816683602, 2900353425561, 814929802743470773345929⟩
def S11 : RS := ⟨2927240728484, 2931083935905, 814930603208242906669274⟩
def S12 : RS := ⟨2954597696219, 2956257351138, 814933560944859459561112⟩
def S13 : RS := ⟨2982763651683, 2977108067910, 814934173344467915914195⟩
def S14 : RS := ⟨3005013399086, 3000813270286, 814936306018606584981968⟩
def S15 : RS := ⟨3022916712147, 3024026339155, 814936574843696154054041⟩
def S16 : RS := ⟨3042257380990, 3043908473603, 814936817672852494913120⟩
def S17 : RS := ⟨3059948383204, 3062838815744, 814937292791412858360581⟩
def S18 : RS := ⟨3078473223986, 3079080021764, 814937511816239908467740⟩
def S19 : RS := ⟨3095977120723, 3094882204043, 814937535921446875190929⟩
def S20 : RS := ⟨3111413092929, 3110634875454, 814937987287357717938353⟩
def S21 : RS := ⟨3125646590274, 3125284054630, 814937996013724899702904⟩
def S22 : RS := ⟨3140724797107, 3138497148214, 814938125856541585301744⟩
def S23 : RS := ⟨3153536343607, 3152710721024, 814938317792224048338112⟩
def S24 : RS := ⟨3166296636706, 3165823716275, 814938361619001515691252⟩
def S25 : RS := ⟨3178384371651, 3178887638586, 814938380110782699602751⟩
def S26 : RS := ⟨3189503598917, 3191614201418, 814938608059671674057577⟩
def S27 : RS := ⟨3201128931161, 3203089089672, 814938775279741000110389⟩
def S28 : RS := ⟨3211317672488, 3214720632461, 814938986541915532343240⟩
def S29 : RS := ⟨3223945391482, 3223424457074, 814939150271347568350640⟩
def S30 : RS := ⟨3235202335576, 3233048357078, 814939244701635084015028⟩
def S31 : RS := ⟨3243851388273, 3244463282145, 814939272968162227966597⟩
def S32 : RS := ⟨3253761338569, 3253732895538, 814939279411634219417722⟩
def S33 : RS := ⟨3264115201517, 3262333834269, 814939408058158860722089⟩
def S34 : RS := ⟨3274024260666, 3270336793080, 814939614145654000918361⟩
def S35 : RS := ⟨3282262208660, 3279956185478, 814939951923398347966261⟩
def S36 : RS := ⟨3289812464700, 3289314991195, 814939997570031054400631⟩
def S37 : RS := ⟨3298361963518, 3297862699731, 814940008081061436952472⟩
def S38 : RS := ⟨3305085828281, 3307244447937, 814940028407517244003949⟩
def S39 : RS := ⟨3312368265516, 3315751904579, 814940133947868891463730⟩
def S40 : RS := ⟨3320665230571, 3322747930336, 814940421174310306535302⟩

theorem c1 : walkR 250 1 S0 = S1 := by decide +kernel
theorem c2 : walkR 250 251 S1 = S2 := by decide +kernel
theorem c3 : walkR 250 501 S2 = S3 := by decide +kernel
theorem c4 : walkR 250 751 S3 = S4 := by decide +kernel
theorem c5 : walkR 250 1001 S4 = S5 := by decide +kernel
theorem c6 : walkR 250 1251 S5 = S6 := by decide +kernel
theorem c7 : walkR 250 1501 S6 = S7 := by decide +kernel
theorem c8 : walkR 250 1751 S7 = S8 := by decide +kernel
theorem c9 : walkR 250 2001 S8 = S9 := by decide +kernel
theorem c10 : walkR 250 2251 S9 = S10 := by decide +kernel
theorem c11 : walkR 250 2501 S10 = S11 := by decide +kernel
theorem c12 : walkR 250 2751 S11 = S12 := by decide +kernel
theorem c13 : walkR 250 3001 S12 = S13 := by decide +kernel
theorem c14 : walkR 250 3251 S13 = S14 := by decide +kernel
theorem c15 : walkR 250 3501 S14 = S15 := by decide +kernel
theorem c16 : walkR 250 3751 S15 = S16 := by decide +kernel
theorem c17 : walkR 250 4001 S16 = S17 := by decide +kernel
theorem c18 : walkR 250 4251 S17 = S18 := by decide +kernel
theorem c19 : walkR 250 4501 S18 = S19 := by decide +kernel
theorem c20 : walkR 250 4751 S19 = S20 := by decide +kernel
theorem c21 : walkR 250 5001 S20 = S21 := by decide +kernel
theorem c22 : walkR 250 5251 S21 = S22 := by decide +kernel
theorem c23 : walkR 250 5501 S22 = S23 := by decide +kernel
theorem c24 : walkR 250 5751 S23 = S24 := by decide +kernel
theorem c25 : walkR 250 6001 S24 = S25 := by decide +kernel
theorem c26 : walkR 250 6251 S25 = S26 := by decide +kernel
theorem c27 : walkR 250 6501 S26 = S27 := by decide +kernel
theorem c28 : walkR 250 6751 S27 = S28 := by decide +kernel
theorem c29 : walkR 250 7001 S28 = S29 := by decide +kernel
theorem c30 : walkR 250 7251 S29 = S30 := by decide +kernel
theorem c31 : walkR 250 7501 S30 = S31 := by decide +kernel
theorem c32 : walkR 250 7751 S31 = S32 := by decide +kernel
theorem c33 : walkR 250 8001 S32 = S33 := by decide +kernel
theorem c34 : walkR 250 8251 S33 = S34 := by decide +kernel
theorem c35 : walkR 250 8501 S34 = S35 := by decide +kernel
theorem c36 : walkR 250 8751 S35 = S36 := by decide +kernel
theorem c37 : walkR 250 9001 S36 = S37 := by decide +kernel
theorem c38 : walkR 250 9251 S37 = S38 := by decide +kernel
theorem c39 : walkR 250 9501 S38 = S39 := by decide +kernel
theorem c40 : walkR 250 9751 S39 = S40 := by decide +kernel

theorem cum0 : walkR (250 * 0) 1 S0 = S0 := rfl
theorem cum1 : walkR (250 * 1) 1 S0 = S1 := by
  rw [show (250 * 1 : ℕ) = 250 * 0 + 250 from rfl, walkR_add, cum0, c1]
theorem cum2 : walkR (250 * 2) 1 S0 = S2 := by
  rw [show (250 * 2 : ℕ) = 250 * 1 + 250 from rfl, walkR_add, cum1, c2]
theorem cum3 : walkR (250 * 3) 1 S0 = S3 := by
  rw [show (250 * 3 : ℕ) = 250 * 2 + 250 from rfl, walkR_add, cum2, c3]
theorem cum4 : walkR (250 * 4) 1 S0 = S4 := by
  rw [show (250 * 4 : ℕ) = 250 * 3 + 250 from rfl, walkR_add, cum3, c4]
theorem cum5 : walkR (250 * 5) 1 S0 = S5 := by
  rw [show (250 * 5 : ℕ) = 250 * 4 + 250 from rfl, walkR_add, cum4, c5]
theorem cum6 : walkR (250 * 6) 1 S0 = S6 := by
  rw [show (250 * 6 : ℕ) = 250 * 5 + 250 from rfl, walkR_add, cum5, c6]
theorem cum7 : walkR (250 * 7) 1 S0 = S7 := by
  rw [show (250 * 7 : ℕ) = 250 * 6 + 250 from rfl, walkR_add, cum6, c7]
theorem cum8 : walkR (250 * 8) 1 S0 = S8 := by
  rw [show (250 * 8 : ℕ) = 250 * 7 + 250 from rfl, walkR_add, cum7, c8]
theorem cum9 : walkR (250 * 9) 1 S0 = S9 := by
  rw [show (250 * 9 : ℕ) = 250 * 8 + 250 from rfl, walkR_add, cum8, c9]
theorem cum10 : walkR (250 * 10) 1 S0 = S10 := by
  rw [show (250 * 10 : ℕ) = 250 * 9 + 250 from rfl, walkR_add, cum9, c10]
theorem cum11 : walkR (250 * 11) 1 S0 = S11 := by
  rw [show (250 * 11 : ℕ) = 250 * 10 + 250 from rfl, walkR_add, cum10, c11]
theorem cum12 : walkR (250 * 12) 1 S0 = S12 := by
  rw [show (250 * 12 : ℕ) = 250 * 11 + 250 from rfl, walkR_add, cum11, c12]
theorem cum13 : walkR (250 * 13) 1 S0 = S13 := by
  rw [show (250 * 13 : ℕ) = 250 * 12 + 250 from rfl, walkR_add, cum12, c13]
theorem cum14 : walkR (250 * 14) 1 S0 = S14 := by
  rw [show (250 * 14 : ℕ) = 250 * 13 + 250 from rfl, walkR_add, cum13, c14]
theorem cum15 : walkR (250 * 15) 1 S0 = S15 := by
  rw [show (250 * 15 : ℕ) = 250 * 14 + 250 from rfl, walkR_add, cum14, c15]
theorem cum16 : walkR (250 * 16) 1 S0 = S16 := by
  rw [show (250 * 16 : ℕ) = 250 * 15 + 250 from rfl, walkR_add, cum15, c16]
theorem cum17 : walkR (250 * 17) 1 S0 = S17 := by
  rw [show (250 * 17 : ℕ) = 250 * 16 + 250 from rfl, walkR_add, cum16, c17]
theorem cum18 : walkR (250 * 18) 1 S0 = S18 := by
  rw [show (250 * 18 : ℕ) = 250 * 17 + 250 from rfl, walkR_add, cum17, c18]
theorem cum19 : walkR (250 * 19) 1 S0 = S19 := by
  rw [show (250 * 19 : ℕ) = 250 * 18 + 250 from rfl, walkR_add, cum18, c19]
theorem cum20 : walkR (250 * 20) 1 S0 = S20 := by
  rw [show (250 * 20 : ℕ) = 250 * 19 + 250 from rfl, walkR_add, cum19, c20]
theorem cum21 : walkR (250 * 21) 1 S0 = S21 := by
  rw [show (250 * 21 : ℕ) = 250 * 20 + 250 from rfl, walkR_add, cum20, c21]
theorem cum22 : walkR (250 * 22) 1 S0 = S22 := by
  rw [show (250 * 22 : ℕ) = 250 * 21 + 250 from rfl, walkR_add, cum21, c22]
theorem cum23 : walkR (250 * 23) 1 S0 = S23 := by
  rw [show (250 * 23 : ℕ) = 250 * 22 + 250 from rfl, walkR_add, cum22, c23]
theorem cum24 : walkR (250 * 24) 1 S0 = S24 := by
  rw [show (250 * 24 : ℕ) = 250 * 23 + 250 from rfl, walkR_add, cum23, c24]
theorem cum25 : walkR (250 * 25) 1 S0 = S25 := by
  rw [show (250 * 25 : ℕ) = 250 * 24 + 250 from rfl, walkR_add, cum24, c25]
theorem cum26 : walkR (250 * 26) 1 S0 = S26 := by
  rw [show (250 * 26 : ℕ) = 250 * 25 + 250 from rfl, walkR_add, cum25, c26]
theorem cum27 : walkR (250 * 27) 1 S0 = S27 := by
  rw [show (250 * 27 : ℕ) = 250 * 26 + 250 from rfl, walkR_add, cum26, c27]
theorem cum28 : walkR (250 * 28) 1 S0 = S28 := by
  rw [show (250 * 28 : ℕ) = 250 * 27 + 250 from rfl, walkR_add, cum27, c28]
theorem cum29 : walkR (250 * 29) 1 S0 = S29 := by
  rw [show (250 * 29 : ℕ) = 250 * 28 + 250 from rfl, walkR_add, cum28, c29]
theorem cum30 : walkR (250 * 30) 1 S0 = S30 := by
  rw [show (250 * 30 : ℕ) = 250 * 29 + 250 from rfl, walkR_add, cum29, c30]
theorem cum31 : walkR (250 * 31) 1 S0 = S31 := by
  rw [show (250 * 31 : ℕ) = 250 * 30 + 250 from rfl, walkR_add, cum30, c31]
theorem cum32 : walkR (250 * 32) 1 S0 = S32 := by
  rw [show (250 * 32 : ℕ) = 250 * 31 + 250 from rfl, walkR_add, cum31, c32]
theorem cum33 : walkR (250 * 33) 1 S0 = S33 := by
  rw [show (250 * 33 : ℕ) = 250 * 32 + 250 from rfl, walkR_add, cum32, c33]
theorem cum34 : walkR (250 * 34) 1 S0 = S34 := by
  rw [show (250 * 34 : ℕ) = 250 * 33 + 250 from rfl, walkR_add, cum33, c34]
theorem cum35 : walkR (250 * 35) 1 S0 = S35 := by
  rw [show (250 * 35 : ℕ) = 250 * 34 + 250 from rfl, walkR_add, cum34, c35]
theorem cum36 : walkR (250 * 36) 1 S0 = S36 := by
  rw [show (250 * 36 : ℕ) = 250 * 35 + 250 from rfl, walkR_add, cum35, c36]
theorem cum37 : walkR (250 * 37) 1 S0 = S37 := by
  rw [show (250 * 37 : ℕ) = 250 * 36 + 250 from rfl, walkR_add, cum36, c37]
theorem cum38 : walkR (250 * 38) 1 S0 = S38 := by
  rw [show (250 * 38 : ℕ) = 250 * 37 + 250 from rfl, walkR_add, cum37, c38]
theorem cum39 : walkR (250 * 39) 1 S0 = S39 := by
  rw [show (250 * 39 : ℕ) = 250 * 38 + 250 from rfl, walkR_add, cum38, c39]
theorem cum40 : walkR (250 * 40) 1 S0 = S40 := by
  rw [show (250 * 40 : ℕ) = 250 * 39 + 250 from rfl, walkR_add, cum39, c40]

theorem plo_3333 : (walkV (3333 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814935125515553732946690 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (3333 - 1 : ℕ) = 250 * 13 + 82 from rfl, walkR_add, cum13]
  rw [show (1 + 250 * 13 : ℕ) = 250 * 13 + 1 from rfl]
  decide +kernel
theorem plo_5000 : (walkV (5000 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814937987166246897367623 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (5000 - 1 : ℕ) = 250 * 19 + 249 from rfl, walkR_add, cum19]
  rw [show (1 + 250 * 19 : ℕ) = 250 * 19 + 1 from rfl]
  decide +kernel
theorem plo_10000 : (walkV (10000 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814940420740572327349256 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (10000 - 1 : ℕ) = 250 * 39 + 249 from rfl, walkR_add, cum39]
  rw [show (1 + 250 * 39 : ℕ) = 250 * 39 + 1 from rfl]
  decide +kernel

end G2PlBD

theorem solution :
    ([3333, 5000, 10000]).map (fun k => (walkV (k - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo) = [814935125515553732946690, 814937987166246897367623, 814940420740572327349256] := by
  simp only [List.map_cons, List.map_nil]
  rw [G2PlBD.plo_3333, G2PlBD.plo_5000, G2PlBD.plo_10000]
