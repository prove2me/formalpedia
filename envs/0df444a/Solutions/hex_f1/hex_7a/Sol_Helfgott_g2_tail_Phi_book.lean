-- Prove2me | solution 1 for Helfgott.g2_tail_Phi_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T14:04:50.383977+00:00
-- url     : https://prove2.me/submissions/6b023b9c-c17b-4eb3-829a-d3ce2281ccae

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

set_option maxHeartbeats 10000000

open TernaryGoldbach.MinorArcs.G2TailNum

namespace G2Phi

structure RS where
  P : ℕ
  Q : ℕ
  Plo : ℕ
  Phi : ℕ
deriving DecidableEq, Repr

def stepR (k : ℕ) (s : RS) : RS :=
  let md := muden k
  let P := if md.1 = 1 then s.P + 10 ^ 12 / k else s.P
  let Q := if md.1 = 2 then s.Q + 10 ^ 12 / k else s.Q
  ⟨P, Q, s.Plo + termL k P Q, s.Phi + termU k P Q⟩

def walkR : ℕ → ℕ → RS → RS
  | 0, _, s => s
  | f + 1, k, s => walkR f (k + 1) (stepR k s)

def prj (s : SV) : RS := ⟨s.P, s.Q, s.Plo, s.Phi⟩

theorem prj_stepV (k : ℕ) (s : SV) : prj (stepV k s) = stepR k (prj s) := rfl

theorem prj_walkV (f k : ℕ) (s : SV) : prj (walkV f k s) = walkR f k (prj s) := by
  induction f generalizing k s with
  | zero => rfl
  | succ f ih =>
      show prj (walkV f (k + 1) (stepV k s)) = walkR f (k + 1) (prj (stepV k s))
      exact ih (k + 1) (stepV k s)

theorem Phi_walkV (f k : ℕ) (s : SV) : (walkV f k s).Phi = (walkR f k (prj s)).Phi := by
  have h := congrArg RS.Phi (prj_walkV f k s)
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

def S0 : RS := ⟨0, 0, 0, 0⟩
def S1 : RS := ⟨2623402499216, 2618990629438, 814914091300464978349431, 814914199927934654997674⟩
def S2 : RS := ⟨2833569654830, 2830250099383, 814927680050443500176757, 814927788691682017820140⟩
def S3 : RS := ⟨2954597696219, 2956257351138, 814933560026864286178010, 814933668681350804124868⟩
def S4 : RS := ⟨3042257380990, 3043908473603, 814936816991414269148061, 814936925656969973902102⟩
def S5 : RS := ⟨3111413092929, 3110634875454, 814937987166246897367623, 814938095839590935395096⟩
def S6 : RS := ⟨3166296636706, 3165823716275, 814938361581729945061193, 814938470259662692273250⟩
def S7 : RS := ⟨3211317672488, 3214720632461, 814938984887735265770745, 814939093572929345353757⟩
def S8 : RS := ⟨3253761338569, 3253732895538, 814939279411533156860504, 814939388100993315108351⟩
def S9 : RS := ⟨3289812464700, 3289314991195, 814939997542535811470854, 814940106240994307761068⟩
def S10 : RS := ⟨3320665230571, 3322747930336, 814940420740572327349256, 814940529445472616549748⟩
def S11 : RS := ⟨3350103827551, 3350882278162, 814940749044891846036128, 814940857756735639003647⟩
def S12 : RS := ⟨3373768577726, 3370538571941, 814940884481102988162453, 814940993196246650988643⟩

theorem c1 : walkR 999 1 S0 = S1 := by decide +kernel
theorem c2 : walkR 1000 1000 S1 = S2 := by decide +kernel
theorem c3 : walkR 1000 2000 S2 = S3 := by decide +kernel
theorem c4 : walkR 1000 3000 S3 = S4 := by decide +kernel
theorem c5 : walkR 1000 4000 S4 = S5 := by decide +kernel
theorem c6 : walkR 1000 5000 S5 = S6 := by decide +kernel
theorem c7 : walkR 1000 6000 S6 = S7 := by decide +kernel
theorem c8 : walkR 1000 7000 S7 = S8 := by decide +kernel
theorem c9 : walkR 1000 8000 S8 = S9 := by decide +kernel
theorem c10 : walkR 1000 9000 S9 = S10 := by decide +kernel
theorem c11 : walkR 1000 10000 S10 = S11 := by decide +kernel
theorem c12 : walkR 815 11000 S11 = S12 := by decide +kernel

theorem chain : walkR 11814 1 S0 = S12 := by
  rw [show (11814 : ℕ) = 999 + 10815 from rfl, walkR_add]
  rw [c1]
  rw [show (1 + 999 : ℕ) = 1000 from rfl]
  rw [show (10815 : ℕ) = 1000 + 9815 from rfl, walkR_add]
  rw [c2]
  rw [show (1000 + 1000 : ℕ) = 2000 from rfl]
  rw [show (9815 : ℕ) = 1000 + 8815 from rfl, walkR_add]
  rw [c3]
  rw [show (2000 + 1000 : ℕ) = 3000 from rfl]
  rw [show (8815 : ℕ) = 1000 + 7815 from rfl, walkR_add]
  rw [c4]
  rw [show (3000 + 1000 : ℕ) = 4000 from rfl]
  rw [show (7815 : ℕ) = 1000 + 6815 from rfl, walkR_add]
  rw [c5]
  rw [show (4000 + 1000 : ℕ) = 5000 from rfl]
  rw [show (6815 : ℕ) = 1000 + 5815 from rfl, walkR_add]
  rw [c6]
  rw [show (5000 + 1000 : ℕ) = 6000 from rfl]
  rw [show (5815 : ℕ) = 1000 + 4815 from rfl, walkR_add]
  rw [c7]
  rw [show (6000 + 1000 : ℕ) = 7000 from rfl]
  rw [show (4815 : ℕ) = 1000 + 3815 from rfl, walkR_add]
  rw [c8]
  rw [show (7000 + 1000 : ℕ) = 8000 from rfl]
  rw [show (3815 : ℕ) = 1000 + 2815 from rfl, walkR_add]
  rw [c9]
  rw [show (8000 + 1000 : ℕ) = 9000 from rfl]
  rw [show (2815 : ℕ) = 1000 + 1815 from rfl, walkR_add]
  rw [c10]
  rw [show (9000 + 1000 : ℕ) = 10000 from rfl]
  rw [show (1815 : ℕ) = 1000 + 815 from rfl, walkR_add]
  rw [c11]
  rw [show (10000 + 1000 : ℕ) = 11000 from rfl]
  rw [show (815 : ℕ) = 815 + 0 from rfl, walkR_add]
  rw [c12]
  rw [show (11000 + 815 : ℕ) = 11815 from rfl]
  rfl

end G2Phi

theorem solution : sV.Phi = 814940993196246650988643 := by
  have e : sV = walkV 11814 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV) := rfl
  rw [e, G2Phi.Phi_walkV]
  have hS : G2Phi.prj (⟨0, 0, 0, 0, .nil, []⟩ : SV) = G2Phi.S0 := rfl
  rw [hS, G2Phi.chain]
  decide
