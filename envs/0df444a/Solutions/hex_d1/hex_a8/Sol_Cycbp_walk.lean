-- Prove2me | solution 1 for Cycbp.walk
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:30:05.940071+00:00
-- url     : https://prove2.me/submissions/e293387d-a1a0-4439-a6ad-b642ffa8249f

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_1b.hex_e2.Thm_Cycbp_mv_two_up
import Theorems.hex_57.hex_8b.Thm_Cycbp_mv_two_down

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

section Cyc

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)

theorem CycOf.mono {G G' : SimpleGraph V} (h : CycOf hk c G) (hle : G ≤ G') : CycOf hk c G' :=
  fun x => hle (h x)

theorem CycOf.proc {G : SimpleGraph V} (h : CycOf hk c G) (i : ℕ) : CycOf hk c (proc k G i) :=
  h.mono hk (le_proc k G i)

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

end Cyc

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} {k : ℕ}
variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

/-- Move (ii) iterated: from `u c_j ∈ H_r`, `u c_{j+2t} ∈ H_{r+n}` for `|t| ≤ n`. -/
theorem solution (hk3 : 3 ≤ k) {u : V} (hu : Off c u) {r : ℕ} {j : ℤ}
    (h : (proc k H r).Adj u (cyc hk c j)) :
    ∀ n : ℕ, ∀ t : ℤ, -(n : ℤ) ≤ t → t ≤ n → (proc k H (r + n)).Adj u (cyc hk c (j + 2 * t)) := by
  intro n
  induction n with
  | zero =>
    intro t h0 h1
    have : t = 0 := by omega
    subst this
    simpa using h
  | succ n ih =>
    intro t h0 h1
    rcases (by omega : (-(n : ℤ) ≤ t ∧ t ≤ n) ∨ t = n + 1 ∨ t = -(n : ℤ) - 1) with ht | ht | ht
    · exact proc_mono k H (by omega) (ih t ht.1 ht.2)
    · have := mv_two_up hk hc (hcyc.proc hk (r + n)) hk3 hu (ih n (by omega) le_rfl)
      rw [show r + (n + 1) = r + n + 1 by omega, proc_succ, ht]
      rwa [show j + 2 * ((n : ℤ) + 1) = j + 2 * (n : ℤ) + 2 by ring]
    · have := mv_two_down hk hc (hcyc.proc hk (r + n)) hk3 hu (ih (-(n : ℤ)) le_rfl (by omega))
      rw [show r + (n + 1) = r + n + 1 by omega, proc_succ, ht]
      rwa [show j + 2 * (-(n : ℤ) - 1) = j + 2 * -(n : ℤ) - 2 by ring]
