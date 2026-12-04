-- Prove2me | solution 1 for MinDegST.Driver.main_trivial_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T00:44:44.546696+00:00
-- url     : https://prove2.me/submissions/960901f2-2cdf-4ec0-a2ba-4f06ff1eee6a

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Group.Action.Defs
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_ifle {x y : ℕ} {a b : Stmt}
    (ht : σ x ≤ σ y → Runs V a σ (fun k σ' => Q (k + 1) σ'))
    (hf : ¬ σ x ≤ σ y → Runs V b σ (fun k σ' => Q (k + 2) σ')) : Runs V (.ifle x y a b) σ Q := by
  by_cases h : σ x ≤ σ y
  · obtain ⟨k, σ', h1, h2⟩ := ht h
    exact ⟨k + 1, σ', .ifle_t _ _ _ _ _ _ _ h h1, h2⟩
  · obtain ⟨k, σ', h1, h2⟩ := hf h
    exact ⟨k + 2, σ', .ifle_f _ _ _ _ _ _ _ h h1, h2⟩

end rules

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_constN {d : ℕ} (c : ℕ) (hV : c ≤ V) (h : Q 1 (update σ d (c : ℤ))) :
    Runs V (.const d (c : ℤ)) σ Q := r_const (by simpa using hV) h

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

end natRules

end MinDegST.RAM
end

section
/-! Pure facts: connectivity of edge lists, the union-find state, degrees. -/

set_option autoImplicit false

namespace MinDegST.Driver

open Function

/-! ## Union-find -/

end MinDegST.Driver
end

section
/-! Small lemmas shared by the phase proofs. -/

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

end MinDegST.Driver
end

section
set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

theorem chk_main_trivial_spec {Vo n B W Z C K1 K2 c2 : ℕ} {E : List (ℕ × ℕ)} {P1 P2 : List Op}
    {σ : Regs} {Q : ℕ → Regs → Prop} (hn : n ≤ 1)
    (h0 : σ 0 = (2 + 2 * E.length : ℕ)) (h1 : σ 1 = B)
    (hI : ∀ p < 3 + 2 * E.length, 1 ≤ p → σ (B + p) = (([n, E.length] ++ pairs E).getD (p - 1) 0 : ℕ))
    (hz : ∀ a, B + (2 + 2 * E.length) + 32 ≤ a → σ a = 0) (hB : 128 ≤ B)
    (hVo : B + 2 * E.length + 200 ≤ Vo)
    (hQ : ∀ t σ', t ≤ 20 → σ' 1 = ((B + (2 + 2 * E.length) + 100 : ℕ) : ℤ) →
      σ' (B + (2 + 2 * E.length) + 100) = 0 → Q t σ') :
    Runs Vo (mainStmt W Z C K1 K2 c2 P1 P2) σ Q := by
  unfold mainStmt parse
  refine r_seq ?_
  refine r_seq (r_const (show (1:ℤ).natAbs ≤ Vo by simp; omega) ?_)
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_seq (r_addN B 1 (by simp (disch := omega) only [update_of_ne]; exact h1)
    (by simp (disch := omega) only [update_of_ne, update_self]; rfl) (by omega) ?_)
  have c1 : σ (B + 1) = (n : ℤ) := by
    rw [hI 1 (by omega) le_rfl]; rfl
  have c2' : σ (B + 2) = (E.length : ℤ) := by
    rw [hI 2 (by omega) (by omega)]; rfl
  refine r_seq (r_loadN (B + 1) (n : ℤ) (by simp) (by
    simp (disch := omega) only [update_of_ne]; exact c1) ?_)
  refine r_seq (r_addN (B + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]; rfl) (by omega) ?_)
  have eB2 : B + 1 + 1 = B + 2 := rfl
  rw [eB2]
  refine r_seq (r_loadN (B + 2) (E.length : ℤ) (by simp) (by
    simp (disch := omega) only [update_of_ne]; exact c2') ?_)
  refine r_seq (r_addN (B + 2) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]; rfl) (by omega) ?_)
  refine r_addN E.length E.length (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update (update (update (update (update σ 3
      (1 : ℤ)) 5 (0 : ℤ)) 33 ((B + 1 : ℕ) : ℤ)) 2 (n : ℤ)) 33 ((B + 2 : ℕ) : ℤ)) 4
      (E.length : ℤ)) 18 ((B + 2 + 1 : ℕ) : ℤ)) 19 ((E.length + E.length : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ]
  have g : ∀ a, a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 18 → a ≠ 19 → a ≠ 33 → τ a = σ a := by
    intro a _ _ _ _ _ _ _
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  have t2 : τ 2 = n := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t3 : τ 3 = ((1 : ℕ) : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]; rfl
  clear hτ
  refine r_ifle (fun _ => ?_) (fun c => absurd (by rw [t2, t3]; exact_mod_cast hn) c)
  unfold trivialOut
  have e1 : τ 1 = B := (g 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans h1
  have e0 : τ 0 = (2 + 2 * E.length : ℕ) := (g 0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).trans h0
  refine r_seq (r_addN B (2 + 2 * E.length) e1 e0 (by omega) ?_)
  refine r_seq (r_constN 100 (by omega) ?_)
  refine r_seq (r_addN (B + (2 + 2 * E.length)) 100
    (by simp (disch := omega) only [update_of_ne, update_self]) (update_self _ _ _) (by omega) ?_)
  refine r_copy (hQ _ _ (by omega) ?_ ?_)
  · rw [update_self, update_self]
  · simp (disch := omega) only [update_of_ne]
    rw [g _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hz _ (by omega)

end MinDegST.Driver
end

theorem solution : type_of% @MinDegST.Driver.chk_main_trivial_spec := @MinDegST.Driver.chk_main_trivial_spec
