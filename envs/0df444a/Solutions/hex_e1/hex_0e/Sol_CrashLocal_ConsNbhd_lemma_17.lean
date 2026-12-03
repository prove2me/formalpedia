-- Prove2me | solution 1 for CrashLocal.ConsNbhd.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T07:09:33.34285+00:00
-- url     : https://prove2.me/submissions/c0f65933-a0cd-458e-b0df-8c93579da353

import Mathlib
import Definitions.hex_e0.hex_4a.Def_CrashLocal_ConsNbhd_Algorithms
import Definitions.hex_c2.hex_61.Def_CrashLocal_ConsNbhd_Problem

open Classical
open CrashLocal.ConsNbhd
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (adv : Adversary V) (R T : ℕ)
private theorem rpTime {r v s} (rle : r ≤ R+T) (hs : alg5Cfg G id lab adv R T r v = some s) : s.round = r ∧ s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold alg5Cfg config at hs; split at hs <;> simp_all [alg5] <;> subst s <;> simp
  | succ r ih =>
    change (if adv.crashTime v = some (r+1) then none else (alg5Cfg G id lab adv R T r v).map _) = some s at hs
    split at hs; · contradiction
    cases hh : alg5Cfg G id lab adv R T r v with
    | none => rw [hh] at hs; contradiction
    | some z =>
      rw [hh] at hs; injection hs with eq; subst s; have ⟨time,me⟩ := ih (by omega) hh
      simp [alg5,time,me,show r < R+T by omega]; split <;> simp [me,time]
private theorem rpFirst {v} (hv : adv.alive (R+T) v) : (∃ H, outputAt G id lab (alg5 R T) adv (R+T) v = some H) ∧ ∀ r < R+T, outputAt G id lab (alg5 R T) adv r v = none := by
  classical
  have one {r} (le : r ≤ R+T) : ∃ s, alg5Cfg G id lab adv R T r v = some s ∧ s.round=r := by
    obtain ⟨s,hs⟩ := (live_cfg G id lab (alg5 R T) adv r v).mpr (aliveEarlier adv hv le); exact ⟨s,hs,(rpTime G id lab adv R T le hs).1⟩
  constructor
  · obtain ⟨s,hs,eq⟩ := one le_rfl; unfold outputAt; change ∃ H, (alg5Cfg G id lab adv R T (R+T) v).bind _ = some H; rw [hs]; simp [alg5,eq]
  · intro r lt; obtain ⟨s,hs,eq⟩ := one lt.le; unfold outputAt; change (alg5Cfg G id lab adv R T r v).bind _ = none; rw [hs]; simp [alg5,eq,lt.ne]
end

theorem solution {V L : Type} [Fintype V] (n cID Δ R T : ℕ) (hΔ : 2 ≤ Δ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) (G : SimpleGraph V) (id : V → ℕ) (lab : V → L)
    (hG : StandingGraph n cID id) (hdeg : MaxDegLe G Δ) (adv : Adversary V) (v : V)
    (hv : adv.alive (R + T) v) :
    (∃ H, outputAt G id lab (alg5 R T) adv (R + T) v = some H) ∧
    ∀ t < R + T, outputAt G id lab (alg5 R T) adv t v = none := by
  exact rpFirst G id lab adv R T hv

