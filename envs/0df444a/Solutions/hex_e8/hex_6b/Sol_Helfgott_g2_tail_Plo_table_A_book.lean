-- Prove2me | solution 1 for Helfgott.g2_tail_Plo_table_A_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T14:32:53.663232+00:00
-- url     : https://prove2.me/submissions/49d56d5d-3632-4187-aab5-7e53fadd3918

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

open TernaryGoldbach.MinorArcs.G2TailNum

namespace G2PlA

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

theorem plo_1 : (walkV (1 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 0 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (1 - 1 : ℕ) = 0 from rfl]
  decide +kernel
theorem plo_2 : (walkV (2 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 693147073758398942546725 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (2 - 1 : ℕ) = 1 from rfl]
  decide +kernel
theorem plo_3 : (walkV (3 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 794513350751989166731925 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (3 - 1 : ℕ) = 2 from rfl]
  decide +kernel
theorem plo_4 : (walkV (4 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 802504519430904684557103 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (4 - 1 : ℕ) = 3 from rfl]
  decide +kernel
theorem plo_5 : (walkV (5 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 808702951411580525109667 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (5 - 1 : ℕ) = 4 from rfl]
  decide +kernel
theorem plo_6 : (walkV (6 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 808905530919064533153571 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (6 - 1 : ℕ) = 5 from rfl]
  decide +kernel
theorem plo_7 : (walkV (7 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 811645987449066550560479 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (7 - 1 : ℕ) = 6 from rfl]
  decide +kernel
theorem plo_8 : (walkV (8 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 811658099139990230619654 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (8 - 1 : ℕ) = 7 from rfl]
  decide +kernel
theorem plo_9 : (walkV (9 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 811668782408512971595668 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (9 - 1 : ℕ) = 8 from rfl]
  decide +kernel
theorem plo_10 : (walkV (10 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 811678338917852010991920 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (10 - 1 : ℕ) = 9 from rfl]
  decide +kernel
theorem plo_11 : (walkV (11 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 812458542430360189003130 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (11 - 1 : ℕ) = 10 from rfl]
  decide +kernel
theorem plo_12 : (walkV (12 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 812458558736533725431771 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (12 - 1 : ℕ) = 11 from rfl]
  decide +kernel
theorem plo_13 : (walkV (13 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 812458573736759222103201 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (13 - 1 : ℕ) = 12 from rfl]
  decide +kernel
theorem plo_14 : (walkV (14 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 812902031931500591822497 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (14 - 1 : ℕ) = 13 from rfl]
  decide +kernel
theorem plo_15 : (walkV (15 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 812904455936766393416093 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (15 - 1 : ℕ) = 14 from rfl]
  decide +kernel
theorem plo_16 : (walkV (16 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813142555178833268684088 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (16 - 1 : ℕ) = 15 from rfl]
  decide +kernel
theorem plo_17 : (walkV (17 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813366215037320568671862 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (17 - 1 : ℕ) = 16 from rfl]
  decide +kernel
theorem plo_18 : (walkV (18 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813366424810211322180289 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (18 - 1 : ℕ) = 17 from rfl]
  decide +kernel
theorem plo_19 : (walkV (19 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813366623238343369253614 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (19 - 1 : ℕ) = 18 from rfl]
  decide +kernel
theorem plo_20 : (walkV (20 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813498554577108024946158 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (20 - 1 : ℕ) = 19 from rfl]
  decide +kernel
theorem plo_21 : (walkV (21 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813624047621647760676261 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (21 - 1 : ℕ) = 20 from rfl]
  decide +kernel
theorem plo_22 : (walkV (22 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813624493756511504233085 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (22 - 1 : ℕ) = 21 from rfl]
  decide +kernel
theorem plo_23 : (walkV (23 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813704248157559356249604 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (23 - 1 : ℕ) = 22 from rfl]
  decide +kernel
theorem plo_24 : (walkV (24 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813704301593485225568519 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (24 - 1 : ℕ) = 23 from rfl]
  decide +kernel
theorem plo_25 : (walkV (25 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813704352847734093134126 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (25 - 1 : ℕ) = 24 from rfl]
  decide +kernel
theorem plo_26 : (walkV (26 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813704402091486456488217 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (26 - 1 : ℕ) = 25 from rfl]
  decide +kernel
theorem plo_27 : (walkV (27 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813757025393293976355376 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (27 - 1 : ℕ) = 26 from rfl]
  decide +kernel
theorem plo_28 : (walkV (28 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813807734690680044379283 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (28 - 1 : ℕ) = 27 from rfl]
  decide +kernel
theorem plo_29 : (walkV (29 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813856664342639988795892 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (29 - 1 : ℕ) = 28 from rfl]
  decide +kernel
theorem plo_30 : (walkV (30 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813856941307311292630742 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (30 - 1 : ℕ) = 29 from rfl]
  decide +kernel
theorem plo_31 : (walkV (31 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 813887394193661787181816 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (31 - 1 : ℕ) = 30 from rfl]
  decide +kernel
theorem plo_32 : (walkV (32 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814012339482252475863159 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (32 - 1 : ℕ) = 31 from rfl]
  decide +kernel
theorem plo_33 : (walkV (33 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814133439684040700142875 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (33 - 1 : ℕ) = 32 from rfl]
  decide +kernel
theorem plo_34 : (walkV (34 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814164836391270556216893 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (34 - 1 : ℕ) = 33 from rfl]
  decide +kernel
theorem plo_35 : (walkV (35 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814165100478357962086336 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (35 - 1 : ℕ) = 34 from rfl]
  decide +kernel
theorem plo_36 : (walkV (36 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814183494945864059086261 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (36 - 1 : ℕ) = 35 from rfl]
  decide +kernel
theorem plo_37 : (walkV (37 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814201385391410359711579 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (37 - 1 : ℕ) = 36 from rfl]
  decide +kernel
theorem plo_38 : (walkV (38 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814201443327904958105116 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (38 - 1 : ℕ) = 37 from rfl]
  decide +kernel
theorem plo_39 : (walkV (39 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814217473258739828334101 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (39 - 1 : ℕ) = 38 from rfl]
  decide +kernel
theorem plo_40 : (walkV (40 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814281996223850581206538 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (40 - 1 : ℕ) = 39 from rfl]
  decide +kernel
theorem plo_41 : (walkV (41 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814344925865373551518226 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (41 - 1 : ℕ) = 40 from rfl]
  decide +kernel
theorem plo_42 : (walkV (42 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814361332094534321420294 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (42 - 1 : ℕ) = 41 from rfl]
  decide +kernel
theorem plo_43 : (walkV (43 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814361454749452290789666 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (43 - 1 : ℕ) = 42 from rfl]
  decide +kernel
theorem plo_44 : (walkV (44 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814371566787600029827380 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (44 - 1 : ℕ) = 43 from rfl]
  decide +kernel
theorem plo_45 : (walkV (45 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814381451569587276721884 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (45 - 1 : ℕ) = 44 from rfl]
  decide +kernel
theorem plo_46 : (walkV (46 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814391119085929776187784 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (46 - 1 : ℕ) = 45 from rfl]
  decide +kernel
theorem plo_47 : (walkV (47 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814391131718896112416905 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (47 - 1 : ℕ) = 46 from rfl]
  decide +kernel
theorem plo_48 : (walkV (48 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814399988193793407995329 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (48 - 1 : ℕ) = 47 from rfl]
  decide +kernel
theorem plo_49 : (walkV (49 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814408662047884086634056 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (49 - 1 : ℕ) = 48 from rfl]
  decide +kernel
theorem plo_50 : (walkV (50 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814417160660555261425545 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (50 - 1 : ℕ) = 49 from rfl]
  decide +kernel
theorem plo_51 : (walkV (51 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814425490972755523385712 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (51 - 1 : ℕ) = 50 from rfl]
  decide +kernel
theorem plo_52 : (walkV (52 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814425506782793787155733 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (52 - 1 : ℕ) = 51 from rfl]
  decide +kernel
theorem plo_53 : (walkV (53 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814425522291670042576676 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (53 - 1 : ℕ) = 52 from rfl]
  decide +kernel
theorem plo_54 : (walkV (54 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814432828350889667959382 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (54 - 1 : ℕ) = 53 from rfl]
  decide +kernel
theorem plo_55 : (walkV (55 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814440000346383079123365 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (55 - 1 : ℕ) = 54 from rfl]
  decide +kernel
theorem plo_56 : (walkV (56 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814440045809160079912455 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (56 - 1 : ℕ) = 55 from rfl]
  decide +kernel
theorem plo_57 : (walkV (57 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814440090467243712074055 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (57 - 1 : ℕ) = 56 from rfl]
  decide +kernel
theorem plo_58 : (walkV (58 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814444517981823043739956 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (58 - 1 : ℕ) = 57 from rfl]
  decide +kernel
theorem plo_59 : (walkV (59 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814463356525897039733973 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (59 - 1 : ℕ) = 58 from rfl]
  decide +kernel
theorem plo_60 : (walkV (60 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814467793374438424164339 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (60 - 1 : ℕ) = 59 from rfl]
  decide +kernel
theorem plo_61 : (walkV (61 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814472156883272167794830 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (61 - 1 : ℕ) = 60 from rfl]
  decide +kernel
theorem plo_62 : (walkV (62 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814472157228875977967899 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (62 - 1 : ℕ) = 61 from rfl]
  decide +kernel
theorem plo_63 : (walkV (63 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814476244741523014341802 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (63 - 1 : ℕ) = 62 from rfl]
  decide +kernel
theorem plo_64 : (walkV (64 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814480267881209567040963 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (64 - 1 : ℕ) = 63 from rfl]
  decide +kernel
theorem plo_65 : (walkV (65 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814484228644118291164883 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (65 - 1 : ℕ) = 64 from rfl]
  decide +kernel
theorem plo_66 : (walkV (66 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814499250960421786544468 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (66 - 1 : ℕ) = 65 from rfl]
  decide +kernel
theorem plo_67 : (walkV (67 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814503205468351727194125 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (67 - 1 : ℕ) = 66 from rfl]
  decide +kernel
theorem plo_68 : (walkV (68 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814503230159269877116469 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (68 - 1 : ℕ) = 67 from rfl]
  decide +kernel
theorem plo_69 : (walkV (69 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814503254489723730979450 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (69 - 1 : ℕ) = 68 from rfl]
  decide +kernel
theorem plo_70 : (walkV (70 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814506839097861519794382 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (70 - 1 : ℕ) = 69 from rfl]
  decide +kernel
theorem plo_71 : (walkV (71 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814506870928684467151808 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (71 - 1 : ℕ) = 70 from rfl]
  decide +kernel
theorem plo_72 : (walkV (72 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814509086627630475160201 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (72 - 1 : ℕ) = 71 from rfl]
  decide +kernel
theorem plo_73 : (walkV (73 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814511271764235497860853 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (73 - 1 : ℕ) = 72 from rfl]
  decide +kernel
theorem plo_74 : (walkV (74 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814520672016427760963001 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (74 - 1 : ℕ) = 73 from rfl]
  decide +kernel
theorem plo_75 : (walkV (75 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814522861500304763060896 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (75 - 1 : ℕ) = 74 from rfl]
  decide +kernel
theorem plo_76 : (walkV (76 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814525021983541343304651 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (76 - 1 : ℕ) = 75 from rfl]
  decide +kernel
theorem plo_77 : (walkV (77 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814527154224357002321620 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (77 - 1 : ℕ) = 76 from rfl]
  decide +kernel
theorem plo_78 : (walkV (78 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814527154823037190369696 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (78 - 1 : ℕ) = 77 from rfl]
  decide +kernel
theorem plo_79 : (walkV (79 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814529178912454438610302 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (79 - 1 : ℕ) = 78 from rfl]
  decide +kernel
theorem plo_80 : (walkV (80 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814537207148928844491508 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (80 - 1 : ℕ) = 79 from rfl]
  decide +kernel
theorem plo_81 : (walkV (81 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814545135653175795142225 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (81 - 1 : ℕ) = 80 from rfl]
  decide +kernel
theorem plo_82 : (walkV (82 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814552966872705188169476 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (82 - 1 : ℕ) = 81 from rfl]
  decide +kernel
theorem plo_83 : (walkV (83 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814555036938555927396906 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (83 - 1 : ℕ) = 82 from rfl]
  decide +kernel
theorem plo_84 : (walkV (84 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814562591928596380054328 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (84 - 1 : ℕ) = 83 from rfl]
  decide +kernel
theorem plo_85 : (walkV (85 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814570057508370565848000 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (85 - 1 : ℕ) = 84 from rfl]
  decide +kernel
theorem plo_86 : (walkV (86 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814572142538499251068645 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (86 - 1 : ℕ) = 85 from rfl]
  decide +kernel
theorem plo_87 : (walkV (87 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814572176891273400631428 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (87 - 1 : ℕ) = 86 from rfl]
  decide +kernel
theorem plo_88 : (walkV (88 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814573267894826934695978 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (88 - 1 : ℕ) = 87 from rfl]
  decide +kernel
theorem plo_89 : (walkV (89 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814574346570392644567032 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (89 - 1 : ℕ) = 88 from rfl]
  decide +kernel
theorem plo_90 : (walkV (90 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814574370567209367086123 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (90 - 1 : ℕ) = 89 from rfl]
  decide +kernel
theorem plo_91 : (walkV (91 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814574394298862435290486 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (91 - 1 : ℕ) = 90 from rfl]
  decide +kernel
theorem plo_92 : (walkV (92 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814575385535415830963643 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (92 - 1 : ℕ) = 91 from rfl]
  decide +kernel
theorem plo_93 : (walkV (93 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814576366055688289522534 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (93 - 1 : ℕ) = 92 from rfl]
  decide +kernel
theorem plo_94 : (walkV (94 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814580763147981457733137 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (94 - 1 : ℕ) = 93 from rfl]
  decide +kernel
theorem plo_95 : (walkV (95 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814590876534024665381669 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (95 - 1 : ℕ) = 94 from rfl]
  decide +kernel
theorem plo_96 : (walkV (96 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814608859325367300147446 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (96 - 1 : ℕ) = 95 from rfl]
  decide +kernel
theorem plo_97 : (walkV (97 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814626655763186966315738 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (97 - 1 : ℕ) = 96 from rfl]
  decide +kernel
theorem plo_98 : (walkV (98 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814636596079801165520930 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (98 - 1 : ℕ) = 97 from rfl]
  decide +kernel
theorem plo_99 : (walkV (99 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814646435477752296679304 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (99 - 1 : ℕ) = 98 from rfl]
  decide +kernel
theorem plo_100 : (walkV (100 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814656175985607949123616 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (100 - 1 : ℕ) = 99 from rfl]
  decide +kernel
theorem plo_101 : (walkV (101 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814665819571379426758851 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (101 - 1 : ℕ) = 100 from rfl]
  decide +kernel
theorem plo_102 : (walkV (102 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814670260355773834040060 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (102 - 1 : ℕ) = 101 from rfl]
  decide +kernel
theorem plo_103 : (walkV (103 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814671534196949403887387 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (103 - 1 : ℕ) = 102 from rfl]
  decide +kernel
theorem plo_104 : (walkV (104 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814671562710456984359078 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (104 - 1 : ℕ) = 103 from rfl]
  decide +kernel
theorem plo_105 : (walkV (105 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814671590951103815498864 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (105 - 1 : ℕ) = 104 from rfl]
  decide +kernel
theorem plo_106 : (walkV (106 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814672168514401222798971 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (106 - 1 : ℕ) = 105 from rfl]
  decide +kernel
theorem plo_107 : (walkV (107 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814672193401938803277965 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (107 - 1 : ℕ) = 106 from rfl]
  decide +kernel
theorem plo_108 : (walkV (108 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814672747487623129828130 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (108 - 1 : ℕ) = 107 from rfl]
  decide +kernel
theorem plo_109 : (walkV (109 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814673296466454176091810 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (109 - 1 : ℕ) = 108 from rfl]
  decide +kernel
theorem plo_111 : (walkV (111 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814682012028968273317409 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (111 - 1 : ℕ) = 110 from rfl]
  decide +kernel
theorem plo_112 : (walkV (112 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814684596043080488029991 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (112 - 1 : ℕ) = 111 from rfl]
  decide +kernel
theorem plo_113 : (walkV (113 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814687157087874235957249 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (113 - 1 : ℕ) = 112 from rfl]
  decide +kernel
theorem plo_114 : (walkV (114 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814693032496368642719568 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (114 - 1 : ℕ) = 113 from rfl]
  decide +kernel
theorem plo_116 : (walkV (116 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814709293190626619820646 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (116 - 1 : ℕ) = 115 from rfl]
  decide +kernel
theorem plo_117 : (walkV (117 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814715051164902341920446 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (117 - 1 : ℕ) = 116 from rfl]
  decide +kernel
theorem plo_119 : (walkV (119 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814723322500692935137605 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (119 - 1 : ℕ) = 118 from rfl]
  decide +kernel
theorem plo_120 : (walkV (120 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814724003626725885118433 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (120 - 1 : ℕ) = 119 from rfl]
  decide +kernel
theorem plo_121 : (walkV (121 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814724679100195333524027 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (121 - 1 : ℕ) = 120 from rfl]
  decide +kernel
theorem plo_123 : (walkV (123 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814725354572266304936262 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (123 - 1 : ℕ) = 122 from rfl]
  decide +kernel
theorem plo_125 : (walkV (125 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814726215269623772120447 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (125 - 1 : ℕ) = 124 from rfl]
  decide +kernel
theorem plo_126 : (walkV (126 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814726640467724225677212 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (126 - 1 : ℕ) = 125 from rfl]
  decide +kernel
theorem plo_128 : (walkV (128 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814727064844570716075149 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (128 - 1 : ℕ) = 127 from rfl]
  decide +kernel
theorem plo_129 : (walkV (129 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814727067364834834219105 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (129 - 1 : ℕ) = 128 from rfl]
  decide +kernel
theorem plo_131 : (walkV (131 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814727467760587186010978 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (131 - 1 : ℕ) = 130 from rfl]
  decide +kernel
theorem plo_133 : (walkV (133 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814728472462584931500472 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (133 - 1 : ℕ) = 132 from rfl]
  decide +kernel
theorem plo_135 : (walkV (135 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814728823073369774137337 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (135 - 1 : ℕ) = 134 from rfl]
  decide +kernel
theorem plo_136 : (walkV (136 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814729168199201047322335 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (136 - 1 : ℕ) = 135 from rfl]
  decide +kernel
theorem plo_138 : (walkV (138 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814729512341050805250344 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (138 - 1 : ℕ) = 137 from rfl]
  decide +kernel
theorem plo_140 : (walkV (140 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814731533015806481008181 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (140 - 1 : ℕ) = 139 from rfl]
  decide +kernel
theorem plo_142 : (walkV (142 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814733544457986811655685 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (142 - 1 : ℕ) = 141 from rfl]
  decide +kernel
theorem plo_144 : (walkV (144 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814733818714479562303597 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (144 - 1 : ℕ) = 143 from rfl]
  decide +kernel
theorem plo_147 : (walkV (147 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814737993208399482383530 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (147 - 1 : ℕ) = 146 from rfl]
  decide +kernel
theorem plo_149 : (walkV (149 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814743383506500374240015 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (149 - 1 : ℕ) = 148 from rfl]
  decide +kernel
theorem plo_151 : (walkV (151 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814745728075630057207397 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (151 - 1 : ℕ) = 150 from rfl]
  decide +kernel
theorem plo_153 : (walkV (153 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814746307852855500453991 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (153 - 1 : ℕ) = 152 from rfl]
  decide +kernel
theorem plo_156 : (walkV (156 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814746874835863579681976 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (156 - 1 : ℕ) = 155 from rfl]
  decide +kernel
theorem plo_158 : (walkV (158 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814747153169396364020090 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (158 - 1 : ℕ) = 157 from rfl]
  decide +kernel
theorem plo_161 : (walkV (161 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814749486793847933013566 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (161 - 1 : ℕ) = 160 from rfl]
  decide +kernel
theorem plo_163 : (walkV (163 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814753970062223194819686 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (163 - 1 : ℕ) = 162 from rfl]
  decide +kernel
theorem plo_166 : (walkV (166 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814756290578060243899964 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (166 - 1 : ℕ) = 165 from rfl]
  decide +kernel
theorem plo_169 : (walkV (169 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814757853935709824149448 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (169 - 1 : ℕ) = 168 from rfl]
  decide +kernel
theorem plo_172 : (walkV (172 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814758146590386143194538 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (172 - 1 : ℕ) = 171 from rfl]
  decide +kernel
theorem plo_175 : (walkV (175 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814758916858260317128155 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (175 - 1 : ℕ) = 174 from rfl]
  decide +kernel
theorem plo_178 : (walkV (178 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814760306092508068148364 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (178 - 1 : ℕ) = 177 from rfl]
  decide +kernel
theorem plo_181 : (walkV (181 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814760568708878946634534 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (181 - 1 : ℕ) = 180 from rfl]
  decide +kernel
theorem plo_185 : (walkV (185 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814763709198140909341538 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (185 - 1 : ℕ) = 184 from rfl]
  decide +kernel
theorem plo_188 : (walkV (188 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814764552104220173668477 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (188 - 1 : ℕ) = 187 from rfl]
  decide +kernel
theorem plo_192 : (walkV (192 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814766627795374718079367 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (192 - 1 : ℕ) = 191 from rfl]
  decide +kernel
theorem plo_196 : (walkV (196 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814773514698191776907367 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (196 - 1 : ℕ) = 195 from rfl]
  decide +kernel
theorem plo_200 : (walkV (200 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814787124536256389869429 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (200 - 1 : ℕ) = 199 from rfl]
  decide +kernel
theorem plo_204 : (walkV (204 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814798535142692262871650 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (204 - 1 : ℕ) = 203 from rfl]
  decide +kernel
theorem plo_208 : (walkV (208 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814800735206215830930218 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (208 - 1 : ℕ) = 207 from rfl]
  decide +kernel
theorem plo_212 : (walkV (212 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814800990484045683401863 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (212 - 1 : ℕ) = 211 from rfl]
  decide +kernel
theorem plo_217 : (walkV (217 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814802829506282444599026 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (217 - 1 : ℕ) = 216 from rfl]
  decide +kernel
theorem plo_222 : (walkV (222 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814817040090590767167086 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (222 - 1 : ℕ) = 221 from rfl]
  decide +kernel
theorem plo_227 : (walkV (227 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814829682765202970473732 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (227 - 1 : ℕ) = 226 from rfl]
  decide +kernel
theorem plo_232 : (walkV (232 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814836367931594513690119 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (232 - 1 : ℕ) = 231 from rfl]
  decide +kernel
theorem plo_238 : (walkV (238 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814838284369877633481956 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (238 - 1 : ℕ) = 237 from rfl]
  decide +kernel
theorem plo_243 : (walkV (243 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814838804460172652248188 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (243 - 1 : ℕ) = 242 from rfl]
  decide +kernel
theorem plo_250 : (walkV (250 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814838944055129192533670 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (250 - 1 : ℕ) = 249 from rfl]
  decide +kernel
theorem plo_256 : (walkV (256 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814839474107652813002670 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (256 - 1 : ℕ) = 250 * 1 + 5 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_263 : (walkV (263 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814839677121270131769719 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (263 - 1 : ℕ) = 250 * 1 + 12 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_270 : (walkV (270 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814839903574288052891737 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (270 - 1 : ℕ) = 250 * 1 + 19 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_277 : (walkV (277 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814840231109161111896435 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (277 - 1 : ℕ) = 250 * 1 + 26 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_285 : (walkV (285 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814842315410583624090843 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (285 - 1 : ℕ) = 250 * 1 + 34 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_294 : (walkV (294 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814852837678952743218944 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (294 - 1 : ℕ) = 250 * 1 + 43 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_303 : (walkV (303 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814858876006057100768091 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (303 - 1 : ℕ) = 250 * 1 + 52 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_312 : (walkV (312 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814858997491764599490629 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (312 - 1 : ℕ) = 250 * 1 + 61 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_322 : (walkV (322 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814860147414850741855393 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (322 - 1 : ℕ) = 250 * 1 + 71 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_333 : (walkV (333 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814860935934406101279024 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (333 - 1 : ℕ) = 250 * 1 + 82 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_344 : (walkV (344 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814864934316253873718808 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (344 - 1 : ℕ) = 250 * 1 + 93 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_357 : (walkV (357 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814868332039050124014032 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (357 - 1 : ℕ) = 250 * 1 + 106 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_370 : (walkV (370 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814869116035358964525947 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (370 - 1 : ℕ) = 250 * 1 + 119 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_384 : (walkV (384 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814869262063102535822158 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (384 - 1 : ℕ) = 250 * 1 + 133 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_400 : (walkV (400 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814870669641628027080593 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (400 - 1 : ℕ) = 250 * 1 + 149 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_416 : (walkV (416 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814871620711775968342585 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (416 - 1 : ℕ) = 250 * 1 + 165 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_434 : (walkV (434 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814872793607830624273594 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (434 - 1 : ℕ) = 250 * 1 + 183 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_454 : (walkV (454 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814877672509520952991541 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (454 - 1 : ℕ) = 250 * 1 + 203 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_476 : (walkV (476 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814880927199265743991863 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (476 - 1 : ℕ) = 250 * 1 + 225 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_500 : (walkV (500 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814883028646840459530129 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (500 - 1 : ℕ) = 250 * 1 + 249 from rfl, walkR_add, cum1]
  rw [show (1 + 250 * 1 : ℕ) = 250 * 1 + 1 from rfl]
  decide +kernel
theorem plo_526 : (walkV (526 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814884171263854139063923 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (526 - 1 : ℕ) = 250 * 2 + 25 from rfl, walkR_add, cum2]
  rw [show (1 + 250 * 2 : ℕ) = 250 * 2 + 1 from rfl]
  decide +kernel
theorem plo_555 : (walkV (555 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814886467974101476465455 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (555 - 1 : ℕ) = 250 * 2 + 54 from rfl, walkR_add, cum2]
  rw [show (1 + 250 * 2 : ℕ) = 250 * 2 + 1 from rfl]
  decide +kernel
theorem plo_588 : (walkV (588 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814895555831647186699164 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (588 - 1 : ℕ) = 250 * 2 + 87 from rfl, walkR_add, cum2]
  rw [show (1 + 250 * 2 : ℕ) = 250 * 2 + 1 from rfl]
  decide +kernel
theorem plo_625 : (walkV (625 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814900306334343396473753 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (625 - 1 : ℕ) = 250 * 2 + 124 from rfl, walkR_add, cum2]
  rw [show (1 + 250 * 2 : ℕ) = 250 * 2 + 1 from rfl]
  decide +kernel
theorem plo_666 : (walkV (666 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814903394838842171627485 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (666 - 1 : ℕ) = 250 * 2 + 165 from rfl, walkR_add, cum2]
  rw [show (1 + 250 * 2 : ℕ) = 250 * 2 + 1 from rfl]
  decide +kernel
theorem plo_714 : (walkV (714 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814910355140425034177963 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (714 - 1 : ℕ) = 250 * 2 + 213 from rfl, walkR_add, cum2]
  rw [show (1 + 250 * 2 : ℕ) = 250 * 2 + 1 from rfl]
  decide +kernel
theorem plo_769 : (walkV (769 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814910598397306509960473 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (769 - 1 : ℕ) = 250 * 3 + 18 from rfl, walkR_add, cum3]
  rw [show (1 + 250 * 3 : ℕ) = 250 * 3 + 1 from rfl]
  decide +kernel
theorem plo_833 : (walkV (833 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814911255162384049335592 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (833 - 1 : ℕ) = 250 * 3 + 82 from rfl, walkR_add, cum3]
  rw [show (1 + 250 * 3 : ℕ) = 250 * 3 + 1 from rfl]
  decide +kernel
theorem plo_909 : (walkV (909 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814911695346378365906568 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (909 - 1 : ℕ) = 250 * 3 + 158 from rfl, walkR_add, cum3]
  rw [show (1 + 250 * 3 : ℕ) = 250 * 3 + 1 from rfl]
  decide +kernel
theorem plo_1000 : (walkV (1000 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814914091300464978349431 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (1000 - 1 : ℕ) = 250 * 3 + 249 from rfl, walkR_add, cum3]
  rw [show (1 + 250 * 3 : ℕ) = 250 * 3 + 1 from rfl]
  decide +kernel
theorem plo_1111 : (walkV (1111 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814916714947096073557077 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (1111 - 1 : ℕ) = 250 * 4 + 110 from rfl, walkR_add, cum4]
  rw [show (1 + 250 * 4 : ℕ) = 250 * 4 + 1 from rfl]
  decide +kernel
theorem plo_1250 : (walkV (1250 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814919629940971464241051 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (1250 - 1 : ℕ) = 250 * 4 + 249 from rfl, walkR_add, cum4]
  rw [show (1 + 250 * 4 : ℕ) = 250 * 4 + 1 from rfl]
  decide +kernel
theorem plo_1428 : (walkV (1428 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814922991664377548185137 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (1428 - 1 : ℕ) = 250 * 5 + 177 from rfl, walkR_add, cum5]
  rw [show (1 + 250 * 5 : ℕ) = 250 * 5 + 1 from rfl]
  decide +kernel
theorem plo_1666 : (walkV (1666 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814925511599626769936967 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (1666 - 1 : ℕ) = 250 * 6 + 165 from rfl, walkR_add, cum6]
  rw [show (1 + 250 * 6 : ℕ) = 250 * 6 + 1 from rfl]
  decide +kernel
theorem plo_2000 : (walkV (2000 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814927680050443500176757 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (2000 - 1 : ℕ) = 250 * 7 + 249 from rfl, walkR_add, cum7]
  rw [show (1 + 250 * 7 : ℕ) = 250 * 7 + 1 from rfl]
  decide +kernel
theorem plo_2500 : (walkV (2500 - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo = 814929802657645658717868 := by
  rw [Plo_walkV]
  have hS : prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = S0 := rfl
  rw [hS]
  rw [show (2500 - 1 : ℕ) = 250 * 9 + 249 from rfl, walkR_add, cum9]
  rw [show (1 + 250 * 9 : ℕ) = 250 * 9 + 1 from rfl]
  decide +kernel

end G2PlA

theorem solution :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 119, 120, 121, 123, 125, 126, 128, 129, 131, 133, 135, 136, 138, 140, 142, 144, 147, 149, 151, 153, 156, 158, 161, 163, 166, 169, 172, 175, 178, 181, 185, 188, 192, 196, 200, 204, 208, 212, 217, 222, 227, 232, 238, 243, 250, 256, 263, 270, 277, 285, 294, 303, 312, 322, 333, 344, 357, 370, 384, 400, 416, 434, 454, 476, 500, 526, 555, 588, 625, 666, 714, 769, 833, 909, 1000, 1111, 1250, 1428, 1666, 2000, 2500]).map (fun k => (walkV (k - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo) = [0, 693147073758398942546725, 794513350751989166731925, 802504519430904684557103, 808702951411580525109667, 808905530919064533153571, 811645987449066550560479, 811658099139990230619654, 811668782408512971595668, 811678338917852010991920, 812458542430360189003130, 812458558736533725431771, 812458573736759222103201, 812902031931500591822497, 812904455936766393416093, 813142555178833268684088, 813366215037320568671862, 813366424810211322180289, 813366623238343369253614, 813498554577108024946158, 813624047621647760676261, 813624493756511504233085, 813704248157559356249604, 813704301593485225568519, 813704352847734093134126, 813704402091486456488217, 813757025393293976355376, 813807734690680044379283, 813856664342639988795892, 813856941307311292630742, 813887394193661787181816, 814012339482252475863159, 814133439684040700142875, 814164836391270556216893, 814165100478357962086336, 814183494945864059086261, 814201385391410359711579, 814201443327904958105116, 814217473258739828334101, 814281996223850581206538, 814344925865373551518226, 814361332094534321420294, 814361454749452290789666, 814371566787600029827380, 814381451569587276721884, 814391119085929776187784, 814391131718896112416905, 814399988193793407995329, 814408662047884086634056, 814417160660555261425545, 814425490972755523385712, 814425506782793787155733, 814425522291670042576676, 814432828350889667959382, 814440000346383079123365, 814440045809160079912455, 814440090467243712074055, 814444517981823043739956, 814463356525897039733973, 814467793374438424164339, 814472156883272167794830, 814472157228875977967899, 814476244741523014341802, 814480267881209567040963, 814484228644118291164883, 814499250960421786544468, 814503205468351727194125, 814503230159269877116469, 814503254489723730979450, 814506839097861519794382, 814506870928684467151808, 814509086627630475160201, 814511271764235497860853, 814520672016427760963001, 814522861500304763060896, 814525021983541343304651, 814527154224357002321620, 814527154823037190369696, 814529178912454438610302, 814537207148928844491508, 814545135653175795142225, 814552966872705188169476, 814555036938555927396906, 814562591928596380054328, 814570057508370565848000, 814572142538499251068645, 814572176891273400631428, 814573267894826934695978, 814574346570392644567032, 814574370567209367086123, 814574394298862435290486, 814575385535415830963643, 814576366055688289522534, 814580763147981457733137, 814590876534024665381669, 814608859325367300147446, 814626655763186966315738, 814636596079801165520930, 814646435477752296679304, 814656175985607949123616, 814665819571379426758851, 814670260355773834040060, 814671534196949403887387, 814671562710456984359078, 814671590951103815498864, 814672168514401222798971, 814672193401938803277965, 814672747487623129828130, 814673296466454176091810, 814682012028968273317409, 814684596043080488029991, 814687157087874235957249, 814693032496368642719568, 814709293190626619820646, 814715051164902341920446, 814723322500692935137605, 814724003626725885118433, 814724679100195333524027, 814725354572266304936262, 814726215269623772120447, 814726640467724225677212, 814727064844570716075149, 814727067364834834219105, 814727467760587186010978, 814728472462584931500472, 814728823073369774137337, 814729168199201047322335, 814729512341050805250344, 814731533015806481008181, 814733544457986811655685, 814733818714479562303597, 814737993208399482383530, 814743383506500374240015, 814745728075630057207397, 814746307852855500453991, 814746874835863579681976, 814747153169396364020090, 814749486793847933013566, 814753970062223194819686, 814756290578060243899964, 814757853935709824149448, 814758146590386143194538, 814758916858260317128155, 814760306092508068148364, 814760568708878946634534, 814763709198140909341538, 814764552104220173668477, 814766627795374718079367, 814773514698191776907367, 814787124536256389869429, 814798535142692262871650, 814800735206215830930218, 814800990484045683401863, 814802829506282444599026, 814817040090590767167086, 814829682765202970473732, 814836367931594513690119, 814838284369877633481956, 814838804460172652248188, 814838944055129192533670, 814839474107652813002670, 814839677121270131769719, 814839903574288052891737, 814840231109161111896435, 814842315410583624090843, 814852837678952743218944, 814858876006057100768091, 814858997491764599490629, 814860147414850741855393, 814860935934406101279024, 814864934316253873718808, 814868332039050124014032, 814869116035358964525947, 814869262063102535822158, 814870669641628027080593, 814871620711775968342585, 814872793607830624273594, 814877672509520952991541, 814880927199265743991863, 814883028646840459530129, 814884171263854139063923, 814886467974101476465455, 814895555831647186699164, 814900306334343396473753, 814903394838842171627485, 814910355140425034177963, 814910598397306509960473, 814911255162384049335592, 814911695346378365906568, 814914091300464978349431, 814916714947096073557077, 814919629940971464241051, 814922991664377548185137, 814925511599626769936967, 814927680050443500176757, 814929802657645658717868] := by
  simp only [List.map_cons, List.map_nil]
  rw [G2PlA.plo_1, G2PlA.plo_2, G2PlA.plo_3, G2PlA.plo_4, G2PlA.plo_5, G2PlA.plo_6, G2PlA.plo_7, G2PlA.plo_8, G2PlA.plo_9, G2PlA.plo_10, G2PlA.plo_11, G2PlA.plo_12, G2PlA.plo_13, G2PlA.plo_14, G2PlA.plo_15]
  rw [G2PlA.plo_16, G2PlA.plo_17, G2PlA.plo_18, G2PlA.plo_19, G2PlA.plo_20, G2PlA.plo_21, G2PlA.plo_22, G2PlA.plo_23, G2PlA.plo_24, G2PlA.plo_25, G2PlA.plo_26, G2PlA.plo_27, G2PlA.plo_28, G2PlA.plo_29, G2PlA.plo_30]
  rw [G2PlA.plo_31, G2PlA.plo_32, G2PlA.plo_33, G2PlA.plo_34, G2PlA.plo_35, G2PlA.plo_36, G2PlA.plo_37, G2PlA.plo_38, G2PlA.plo_39, G2PlA.plo_40, G2PlA.plo_41, G2PlA.plo_42, G2PlA.plo_43, G2PlA.plo_44, G2PlA.plo_45]
  rw [G2PlA.plo_46, G2PlA.plo_47, G2PlA.plo_48, G2PlA.plo_49, G2PlA.plo_50, G2PlA.plo_51, G2PlA.plo_52, G2PlA.plo_53, G2PlA.plo_54, G2PlA.plo_55, G2PlA.plo_56, G2PlA.plo_57, G2PlA.plo_58, G2PlA.plo_59, G2PlA.plo_60]
  rw [G2PlA.plo_61, G2PlA.plo_62, G2PlA.plo_63, G2PlA.plo_64, G2PlA.plo_65, G2PlA.plo_66, G2PlA.plo_67, G2PlA.plo_68, G2PlA.plo_69, G2PlA.plo_70, G2PlA.plo_71, G2PlA.plo_72, G2PlA.plo_73, G2PlA.plo_74, G2PlA.plo_75]
  rw [G2PlA.plo_76, G2PlA.plo_77, G2PlA.plo_78, G2PlA.plo_79, G2PlA.plo_80, G2PlA.plo_81, G2PlA.plo_82, G2PlA.plo_83, G2PlA.plo_84, G2PlA.plo_85, G2PlA.plo_86, G2PlA.plo_87, G2PlA.plo_88, G2PlA.plo_89, G2PlA.plo_90]
  rw [G2PlA.plo_91, G2PlA.plo_92, G2PlA.plo_93, G2PlA.plo_94, G2PlA.plo_95, G2PlA.plo_96, G2PlA.plo_97, G2PlA.plo_98, G2PlA.plo_99, G2PlA.plo_100, G2PlA.plo_101, G2PlA.plo_102, G2PlA.plo_103, G2PlA.plo_104, G2PlA.plo_105]
  rw [G2PlA.plo_106, G2PlA.plo_107, G2PlA.plo_108, G2PlA.plo_109, G2PlA.plo_111, G2PlA.plo_112, G2PlA.plo_113, G2PlA.plo_114, G2PlA.plo_116, G2PlA.plo_117, G2PlA.plo_119, G2PlA.plo_120, G2PlA.plo_121, G2PlA.plo_123, G2PlA.plo_125]
  rw [G2PlA.plo_126, G2PlA.plo_128, G2PlA.plo_129, G2PlA.plo_131, G2PlA.plo_133, G2PlA.plo_135, G2PlA.plo_136, G2PlA.plo_138, G2PlA.plo_140, G2PlA.plo_142, G2PlA.plo_144, G2PlA.plo_147, G2PlA.plo_149, G2PlA.plo_151, G2PlA.plo_153]
  rw [G2PlA.plo_156, G2PlA.plo_158, G2PlA.plo_161, G2PlA.plo_163, G2PlA.plo_166, G2PlA.plo_169, G2PlA.plo_172, G2PlA.plo_175, G2PlA.plo_178, G2PlA.plo_181, G2PlA.plo_185, G2PlA.plo_188, G2PlA.plo_192, G2PlA.plo_196, G2PlA.plo_200]
  rw [G2PlA.plo_204, G2PlA.plo_208, G2PlA.plo_212, G2PlA.plo_217, G2PlA.plo_222, G2PlA.plo_227, G2PlA.plo_232, G2PlA.plo_238, G2PlA.plo_243, G2PlA.plo_250, G2PlA.plo_256, G2PlA.plo_263, G2PlA.plo_270, G2PlA.plo_277, G2PlA.plo_285]
  rw [G2PlA.plo_294, G2PlA.plo_303, G2PlA.plo_312, G2PlA.plo_322, G2PlA.plo_333, G2PlA.plo_344, G2PlA.plo_357, G2PlA.plo_370, G2PlA.plo_384, G2PlA.plo_400, G2PlA.plo_416, G2PlA.plo_434, G2PlA.plo_454, G2PlA.plo_476, G2PlA.plo_500]
  rw [G2PlA.plo_526, G2PlA.plo_555, G2PlA.plo_588, G2PlA.plo_625, G2PlA.plo_666, G2PlA.plo_714, G2PlA.plo_769, G2PlA.plo_833, G2PlA.plo_909, G2PlA.plo_1000, G2PlA.plo_1111, G2PlA.plo_1250, G2PlA.plo_1428, G2PlA.plo_1666, G2PlA.plo_2000]
  rw [G2PlA.plo_2500]
