-- Prove2me | solution 1 for MinDegST.Driver.trial_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T00:56:36.273398+00:00
-- url     : https://prove2.me/submissions/8474c257-c592-4206-9e64-ffbbd6d0b890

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
import Theorems.hex_2f.hex_d2.Thm_MinDegST_Driver_check_spec
import Theorems.hex_47.hex_61.Thm_MinDegST_Chains_sim_spec

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

theorem r_mul {d a b : ℕ} (hv : (σ a * σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a * σ b))) :
    Runs V (.mul d a b) σ Q := ⟨1, _, .mul d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

theorem r_ifle {x y : ℕ} {a b : Stmt}
    (ht : σ x ≤ σ y → Runs V a σ (fun k σ' => Q (k + 1) σ'))
    (hf : ¬ σ x ≤ σ y → Runs V b σ (fun k σ' => Q (k + 2) σ')) : Runs V (.ifle x y a b) σ Q := by
  by_cases h : σ x ≤ σ y
  · obtain ⟨k, σ', h1, h2⟩ := ht h
    exact ⟨k + 1, σ', .ifle_t _ _ _ _ _ _ _ h h1, h2⟩
  · obtain ⟨k, σ', h1, h2⟩ := hf h
    exact ⟨k + 2, σ', .ifle_f _ _ _ _ _ _ _ h h1, h2⟩

end rules

/-- **While rule** with an invariant `I` and a potential `Φ` that pays for every iteration
(body cost plus the two jumps). Amortized loop bounds are expressed through `Φ`. -/
theorem r_while {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : Regs → Prop) (Φ : Regs → ℕ) (h0 : I σ)
    (hstep : ∀ σ, I σ → σ x < σ y →
      Runs V body σ (fun k σ' => I σ' ∧ k + 2 + Φ σ' ≤ Φ σ))
    (hQ : ∀ k σ', I σ' → ¬ σ' x < σ' y → k + Φ σ' ≤ Φ σ + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ n σ, Φ σ = n → I σ → ∃ k σ', Exec V (.whilelt x y body) σ k σ' ∧
      I σ' ∧ ¬ σ' x < σ' y ∧ k + Φ σ' ≤ Φ σ + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hn hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, hI1, hk1⟩ := hstep σ hI hc
        obtain ⟨k2, σ2, h2, hI2, hc2, hk2⟩ := ih (Φ σ1) (by omega) σ1 rfl hI1
        exact ⟨k1 + k2 + 2, σ2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', h1, h2, h3, h4⟩ := key _ σ rfl h0
  exact ⟨k, σ', h1, hQ k σ' h2 h3 h4⟩

/-- **While rule with an indexed invariant**: `I p σ` says that the invariant holds with
remaining potential `p` (for potentials that are not a function of the registers). -/
theorem r_whileP {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (p0 : ℕ) (h0 : I p0 σ)
    (hstep : ∀ p σ, I p σ → σ x < σ y →
      Runs V body σ (fun k σ' => ∃ p', I p' σ' ∧ k + 2 + p' ≤ p))
    (hQ : ∀ k p σ', I p σ' → ¬ σ' x < σ' y → k + p ≤ p0 + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ p σ, I p σ → ∃ k σ' p', Exec V (.whilelt x y body) σ k σ' ∧
      I p' σ' ∧ ¬ σ' x < σ' y ∧ k + p' ≤ p + 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro σ hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, p1, hI1, hk1⟩ := hstep p σ hI hc
        obtain ⟨k2, σ2, p2, h2, hI2, hc2, hk2⟩ := ih p1 (by omega) σ1 hI1
        exact ⟨k1 + k2 + 2, σ2, p2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, p, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', p', h1, h2, h3, h4⟩ := key p0 σ h0
  exact ⟨k, σ', h1, hQ k p' σ' h2 h3 h4⟩

/-- **Counted loop rule**: register `x` holds the iteration number `m`, register `y` holds `N`,
the body (cost at most `c`) advances `x` by one and keeps `y`. -/
theorem r_count {V x y N c : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (h0 : I 0 σ) (hx : σ x = 0) (hy : σ y = N)
    (hstep : ∀ m < N, ∀ σ, I m σ → σ x = m → σ y = N →
      Runs V body σ (fun k σ' => k ≤ c ∧ I (m + 1) σ' ∧ σ' x = (m + 1 : ℕ) ∧ σ' y = N))
    (hQ : ∀ k σ', k ≤ N * (c + 2) + 1 → I N σ' → σ' x = N → σ' y = N → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  refine r_while (fun σ => ∃ m ≤ N, I m σ ∧ σ x = (m : ℕ) ∧ σ y = N)
    (fun σ => (N - (σ x).toNat) * (c + 2)) ⟨0, by omega, h0, by simpa using hx, hy⟩ ?_ ?_
  · rintro τ ⟨m, hm, hI, hxm, hyN⟩ hlt
    have hmN : m < N := by rw [hxm, hyN] at hlt; exact_mod_cast hlt
    refine r_mono (hstep m hmN τ hI hxm hyN) ?_
    rintro k τ' ⟨hk, hI', hx', hy'⟩
    refine ⟨⟨m + 1, by omega, hI', hx', hy'⟩, ?_⟩
    simp only [hx', hxm, Int.toNat_natCast]
    have e : N - m = (N - (m + 1)) + 1 := by omega
    rw [e, add_mul, one_mul]
    omega
  · rintro k τ ⟨m, hm, hI, hxm, hyN⟩ hnlt hk
    have hmN : m = N := by
      rw [hxm, hyN] at hnlt
      have : ¬ m < N := by exact_mod_cast hnlt
      omega
    subst hmN
    refine hQ k τ ?_ hI hxm hyN
    simp only [hx, Int.toNat_zero, Nat.sub_zero] at hk
    omega

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_constN {d : ℕ} (c : ℕ) (hV : c ≤ V) (h : Q 1 (update σ d (c : ℤ))) :
    Runs V (.const d (c : ℤ)) σ Q := r_const (by simpa using hV) h

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

theorem r_subN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hyx : y ≤ x) (hV : x ≤ V)
    (h : Q 1 (update σ d ((x - y : ℕ) : ℤ))) : Runs V (.sub d a b) σ Q := by
  have e : σ a - σ b = ((x - y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_sub hyx]
  refine r_sub ?_ (by rw [e]; exact h)
  rw [e, Int.natAbs_natCast]
  exact le_trans (Nat.sub_le _ _) hV

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

/-- Store register `s` at the (natural) address held in register `a`. -/
theorem r_storeN {a s : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ s = v)
    (h : Q 1 (update σ x v)) : Runs V (.store a s) σ Q := by
  refine r_store ?_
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

lemma pairs_cons (e : ℕ × ℕ) (l : List (ℕ × ℕ)) : pairs (e :: l) = e.1 :: e.2 :: pairs l := rfl

lemma pairs_length (l : List (ℕ × ℕ)) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [pairs_cons]; simp only [List.length_cons, ih]; omega

lemma forestL_nil : ForestL [] := fun p e s h => by simp at h

lemma degL_nil (v : ℕ) : degL [] v = 0 := rfl

lemma good_nil (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Good n E k [] :=
  ⟨fun e he => by simp at he, forestL_nil, fun v => by simp [degL_nil]⟩

/-! ## Union-find -/

end MinDegST.Driver
end

section
/-! Small lemmas shared by the phase proofs. -/

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

lemma lay (q : Par) : q.B + 2 * q.m + 102 = q.HA ∧ q.HA + q.n * q.n = q.PA ∧ q.PA + q.n = q.SZ ∧
    q.SZ + q.n = q.DG ∧ q.DG + q.n = q.FC ∧ q.FC + 2 * q.n = q.BS ∧ q.BS + 2 * q.n + 8 = q.BL := by
  unfold Par.BL Par.BS Par.FC Par.DG Par.SZ Par.PA Par.HA
  omega

lemma static_congr {q : Par} {σ σ' : Regs} (h : Static q σ) (e : ∀ a, IsStatic q a → σ' a = σ a) :
    Static q σ' := by
  have L := lay q
  have r : ∀ a, 2 ≤ a → a < 20 → σ' a = σ a := fun a h1 h2 => e a (Or.inl ⟨h1, h2⟩)
  have mat : ∀ u < q.n, ∀ v < q.n, σ' (q.HA + (u * q.n + v)) = σ (q.HA + (u * q.n + v)) := by
    intro u hu v hv
    have : u * q.n + v < q.n * q.n := by
      calc u * q.n + v < u * q.n + q.n := by omega
        _ = (u + 1) * q.n := by ring
        _ ≤ q.n * q.n := Nat.mul_le_mul_right _ hu
    exact e _ (Or.inr ⟨by omega, by omega⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 17
    · rw [r _ (by omega) (by omega)]
      first
        | exact h.r2 | exact h.r3 | exact h.r4 | exact h.r5 | exact h.r7 | exact h.r8
        | exact h.r9 | exact h.r10 | exact h.r11 | exact h.r12 | exact h.r13 | exact h.r14
        | exact h.r15 | exact h.r16 | exact h.r17 | exact h.r18 | exact h.r19
  · intro j hj
    have hm : q.E.length = q.m := rfl
    rw [e _ (Or.inr ⟨by omega, by omega⟩)]
    exact h.edges j hj
  · intro u hu v hv ha
    rw [mat u hu v hv]; exact h.mat1 u hu v hv ha
  · intro u hu v hv ha
    rw [mat u hu v hv]; exact h.mat0 u hu v hv ha

lemma copy_spec {Vo s d c S D N : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}
    (hs : σ s = S) (hd : σ d = D) (hc : σ c = N) (h3 : σ 3 = ((1 : ℕ) : ℤ))
    (hs' : s < 128 ∧ s ≠ 30 ∧ s ≠ 31 ∧ s ≠ 32) (hd' : d < 128 ∧ d ≠ 30 ∧ d ≠ 31 ∧ d ≠ 32)
    (hc' : c < 128 ∧ c ≠ 30 ∧ c ≠ 31 ∧ c ≠ 32)
    (hS : 128 ≤ S) (hD : 128 ≤ D) (hdis : S + N ≤ D ∨ D + N ≤ S)
    (hSV : S + N ≤ Vo) (hDV : D + N ≤ Vo) (h1 : 1 ≤ Vo)
    (hQ : ∀ k σ', k ≤ 7 * N + 3 → (∀ i < N, σ' (D + i) = σ (S + i)) →
      (∀ a, a ≠ 30 → a ≠ 31 → a ≠ 32 → (a < D ∨ D + N ≤ a) → σ' a = σ a) → Q k σ') :
    Runs Vo (copyBlk s d c) σ Q := by
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_count (N := N) (c := 5)
    (fun i τ => (∀ j < i, τ (D + j) = σ (S + j)) ∧
      ∀ a, a ≠ 30 → a ≠ 31 → a ≠ 32 → (a < D ∨ D + i ≤ a) → τ a = σ a) ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun j hj => by omega, fun a ha _ _ _ => update_of_ne ha _ _⟩
  · simp
  · rw [update_of_ne (by omega)]; exact hc
  · rintro i hi τ ⟨hI, hfr⟩ h30 hcτ
    have es : τ s = (S : ℤ) := by
      rw [hfr s hs'.2.1 hs'.2.2.1 hs'.2.2.2 (Or.inl (by omega))]; exact hs
    have ed : τ d = (D : ℤ) := by
      rw [hfr d hd'.2.1 hd'.2.2.1 hd'.2.2.2 (Or.inl (by omega))]; exact hd
    have e3 : τ 3 = ((1 : ℕ) : ℤ) := by
      rw [hfr 3 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact h3
    refine r_seq (r_addN S i es h30 (by omega) ?_)
    refine r_seq (r_loadN (S + i) (σ (S + i)) (by simp) ?_ ?_)
    · rw [update_of_ne (by omega)]
      exact hfr _ (by omega) (by omega) (by omega) (by omega)
    refine r_seq (r_addN D i ?_ ?_ (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact ed
    · simp (disch := omega) only [update_of_ne]; exact h30
    refine r_seq (r_storeN (D + i) (σ (S + i)) (by simp) ?_ ?_)
    · simp (disch := omega) only [update_of_ne, update_self]
    refine r_addN i 1 ?_ ?_ (by omega) ?_
    · simp (disch := omega) only [update_of_ne]; exact h30
    · simp (disch := omega) only [update_of_ne]; exact e3
    refine ⟨by omega, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro j hj
      rw [update_of_ne (by omega)]
      by_cases e : j = i
      · subst e; rw [update_self]
      · simp (disch := omega) only [update_of_ne]
        exact hI j (by omega)
    · intro a h30' h31 h32 ha
      simp (disch := omega) only [update_of_ne]
      exact hfr a h30' h31 h32 (by omega)
    · simp
    · simp (disch := omega) only [update_of_ne]; exact hcτ
  · rintro k τ hk ⟨hI, hfr⟩ _ _
    exact hQ _ _ (by omega) hI hfr

lemma inp_length (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) (F : List (ℕ × ℕ)) :
    (inp n E k F).length = 4 + 2 * E.length + 2 * F.length := by
  unfold inp
  simp only [List.length_append, List.length_cons, List.length_nil, pairs_length]
  omega

lemma getD_app_l (l l' : List ℕ) (i : ℕ) (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_app_r (l l' : List ℕ) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

lemma getD_out (l : List ℕ) (i : ℕ) (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

lemma getD_mid (l₁ l₂ l₃ : List ℕ) (i : ℕ) (h : i < l₂.length) :
    (l₁ ++ l₂ ++ l₃).getD (l₁.length + i) 0 = l₂.getD i 0 := by
  rw [getD_app_l _ _ _ (by rw [List.length_append]; omega),
    getD_app_r _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- The cells of a block which holds the input of a subroutine. -/
lemma block_eq {n k : ℕ} {E F : List (ℕ × ℕ)} {σ : Regs} {b V : ℕ}
    (h0 : σ b = ((4 + 2 * E.length + 2 * F.length : ℕ) : ℤ))
    (h1 : σ (b + 1) = n) (h2 : σ (b + 2) = E.length)
    (hE : ∀ i < 2 * E.length, σ (b + 3 + i) = ((pairs E).getD i 0 : ℕ))
    (hk : σ (b + 3 + 2 * E.length) = k) (he : σ (b + 4 + 2 * E.length) = F.length)
    (hF : ∀ i < 2 * F.length, σ (b + 5 + 2 * E.length + i) = ((pairs F).getD i 0 : ℕ))
    (hz : ∀ j, 4 + 2 * E.length + 2 * F.length < j → j ≤ V → σ (b + j) = 0) :
    ∀ j ≤ V, σ (b + j) = memOf (inp n E k F) j := by
  intro j hj
  unfold memOf
  by_cases j0 : j = 0
  · subst j0; rw [if_pos rfl, inp_length]; exact h0
  rw [if_neg j0]
  have hpE := pairs_length E
  have hpF := pairs_length F
  by_cases c1 : j = 1
  · subst c1; simpa [inp] using h1
  by_cases c2 : j = 2
  · subst c2; simpa [inp] using h2
  by_cases c3 : j < 3 + 2 * E.length
  · obtain ⟨i, rfl⟩ : ∃ i, j = 3 + i := ⟨j - 3, by omega⟩
    have : (inp n E k F).getD (3 + i - 1) 0 = (pairs E).getD i 0 := by
      have := getD_mid [n, E.length] (pairs E) ([k, F.length] ++ pairs F) i (by omega)
      rw [show 3 + i - 1 = [n, E.length].length + i by simp only [List.length_cons, List.length_nil]; omega, ← this]
      simp [inp]
    rw [this, ← hE i (by omega), Nat.add_assoc]
  have key : ∀ t, (inp n E k F).getD (2 + 2 * E.length + t) 0
      = ([k, F.length] ++ pairs F).getD t 0 := by
    intro t
    have : inp n E k F = ([n, E.length] ++ pairs E) ++ ([k, F.length] ++ pairs F) := by
      simp [inp]
    rw [this, getD_app_r _ _ _ (by simp [hpE]; omega)]
    congr 1
    simp [hpE]; omega
  obtain ⟨t, rfl⟩ : ∃ t, j = 3 + 2 * E.length + t := ⟨j - (3 + 2 * E.length), by omega⟩
  rw [show 3 + 2 * E.length + t - 1 = 2 + 2 * E.length + t by omega, key]
  match t with
  | 0 => simpa [← Nat.add_assoc] using hk
  | 1 =>
    rw [show b + (3 + 2 * E.length + 1) = b + 4 + 2 * E.length by omega]
    simpa using he
  | t + 2 =>
    have : ([k, F.length] ++ pairs F).getD (t + 2) 0 = (pairs F).getD t 0 := by simp
    rw [this]
    by_cases ct : t < 2 * F.length
    · rw [← hF t ct]; congr 1; omega
    · rw [getD_out _ _ (by omega), Nat.cast_zero]
      exact hz _ (by omega) hj

set_option maxHeartbeats 2000000 in
lemma build_spec {Vo b k : ℕ} {q : Par} {σ : Regs} {F : List (ℕ × ℕ)} {Q : ℕ → Regs → Prop}
    (hq : Static q σ) (hB : 128 ≤ q.B) (hVin : 4 + 2 * q.m + 2 * q.n ≤ q.V)
    (h20 : σ 20 = k) (h21 : σ 21 = F.length) (h23 : σ 23 = b) (hF : EMem σ q.FC F)
    (hFn : F.length ≤ q.n) (hb : q.BL ≤ b) (hbV : b + q.V * q.V + 2 * q.V + 2 ≤ Vo)
    (hz : ∀ a, b ≤ a → σ a = 0)
    (hQ : ∀ t σ', t ≤ 16 * (q.m + q.n) + 40 →
      (∀ j ≤ q.V, σ' (b + j) = memOf (inp q.n q.E k F) j) →
      (∀ a, (a < 30 ∨ 37 ≤ a) → (a < b ∨ b + q.V < a) → σ' a = σ a) → Q t σ') :
    Runs Vo buildInput σ Q := by
  have L := lay q
  have hm : q.E.length = q.m := rfl
  have h3 := hq.r3
  have h19 := hq.r19
  refine r_seq (r_addN F.length F.length h21 h21 (by omega) ?_)
  refine r_seq (r_constN 4 (by omega) ?_)
  refine r_seq (r_addN 4 (2 * q.m) ?_ ?_ (by omega) ?_)
  · simp
  · simp (disch := omega) only [update_of_ne]; exact h19
  refine r_seq (r_addN (4 + 2 * q.m) (F.length + F.length) ?_ ?_ (by omega) ?_)
  · rw [update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  refine r_seq (r_storeN b ((4 + 2 * q.m + 2 * F.length : ℕ) : ℤ) ?_ ?_ ?_)
  · simp (disch := omega) only [update_of_ne]; exact h23
  · rw [update_self]; congr 1; omega
  refine r_seq (r_addN b 1 ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne]; exact h23
  · simp (disch := omega) only [update_of_ne]; exact h3
  refine r_seq (r_storeN (b + 1) (q.n : ℤ) ?_ ?_ ?_)
  · rw [update_self]
  · simp (disch := omega) only [update_of_ne]; exact hq.r2
  refine r_seq (r_addN (b + 1) 1 ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne]; exact h3
  refine r_seq (r_storeN (b + 1 + 1) (q.m : ℤ) ?_ ?_ ?_)
  · rw [update_self]
  · simp (disch := omega) only [update_of_ne]; exact hq.r4
  refine r_seq (r_addN (b + 1 + 1) 1 ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne]; exact h3
  refine r_seq (copy_spec (S := q.B + 3) (D := b + 1 + 1 + 1) (N := 2 * q.m) ?_ ?_ ?_ ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun t1 σ1 ht1 c1 f1 => ?_))
  · simp (disch := omega) only [update_of_ne]; exact hq.r18
  · rw [update_self]
  · simp (disch := omega) only [update_of_ne]; exact h19
  · simp (disch := omega) only [update_of_ne]; exact h3
  have g1 : ∀ a, a < 30 → σ1 a = σ a := by
    intro a ha
    rw [f1 a (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [update_of_ne]
  have g36 : σ1 36 = ((b + 3 : ℕ) : ℤ) := by
    rw [f1 36 (by omega) (by omega) (by omega) (by omega), update_self]
  have g33 : σ1 33 = ((F.length + F.length : ℕ) : ℤ) := by
    rw [f1 33 (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [update_of_ne, update_self]
  refine r_seq (r_addN (b + 3) (2 * q.m) g36 ((g1 19 (by omega)).trans h19) (by omega) ?_)
  refine r_seq (r_storeN (b + 3 + 2 * q.m) (k : ℤ) ?_ ?_ ?_)
  · rw [update_self]
  · simp (disch := omega) only [update_of_ne]; rw [g1 20 (by omega)]; exact h20
  refine r_seq (r_addN (b + 3 + 2 * q.m) 1 ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne]; rw [g1 3 (by omega)]; exact h3
  refine r_seq (r_storeN (b + 3 + 2 * q.m + 1) (F.length : ℤ) ?_ ?_ ?_)
  · rw [update_self]
  · simp (disch := omega) only [update_of_ne]; rw [g1 21 (by omega)]; exact h21
  refine r_seq (r_addN (b + 3 + 2 * q.m + 1) 1 ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne]; rw [g1 3 (by omega)]; exact h3
  refine copy_spec (S := q.FC) (D := b + 3 + 2 * q.m + 1 + 1) (N := F.length + F.length)
    ?_ ?_ ?_ ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun t2 σ2 ht2 c2 f2 => ?_)
  · simp (disch := omega) only [update_of_ne]; rw [g1 11 (by omega)]; exact hq.r11
  · rw [update_self]
  · simp (disch := omega) only [update_of_ne]; exact g33
  · simp (disch := omega) only [update_of_ne]; rw [g1 3 (by omega)]; exact h3
  -- cells of the block after the second copy
  have low : ∀ a, 128 ≤ a → a < b + 3 + 2 * q.m + 1 + 1 →
      a ≠ b + 3 + 2 * q.m → a ≠ b + 3 + 2 * q.m + 1 → σ2 a = σ1 a := by
    intro a h1 h2 h3' h4
    rw [f2 a (by omega) (by omega) (by omega) (Or.inl h2)]
    simp (disch := omega) only [update_of_ne]
  refine hQ _ _ (by omega) ?_ ?_
  · refine block_eq (E := q.E) (F := F) (n := q.n) (k := k) (b := b) (V := q.V)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [low b (by omega) (by omega) (by omega) (by omega),
        f1 b (by omega) (by omega) (by omega) (by omega)]
      simp (disch := omega) only [update_of_ne, update_self]
    · rw [low (b+1) (by omega) (by omega) (by omega) (by omega),
        f1 (b+1) (by omega) (by omega) (by omega) (by omega)]
      simp (disch := omega) only [update_of_ne, update_self]
    · rw [low (b+2) (by omega) (by omega) (by omega) (by omega),
        f1 (b+2) (by omega) (by omega) (by omega) (by omega)]
      rw [show b + 2 = b + 1 + 1 by omega]
      simp (disch := omega) only [update_of_ne, update_self]
    · intro i hi
      rw [hm] at hi
      rw [low (b+3+i) (by omega) (by omega) (by omega) (by omega),
        show b + 3 + i = b + 1 + 1 + 1 + i by omega, c1 i hi]
      simp (disch := omega) only [update_of_ne]
      exact hq.edges i hi
    · rw [hm, f2 _ (by omega) (by omega) (by omega) (Or.inl (by omega))]
      simp (disch := omega) only [update_of_ne, update_self]
    · rw [hm, show b + 4 + 2 * q.m = b + 3 + 2 * q.m + 1 by omega,
        f2 _ (by omega) (by omega) (by omega) (Or.inl (by omega))]
      simp (disch := omega) only [update_of_ne, update_self]
    · intro i hi
      rw [hm, show b + 5 + 2 * q.m + i = b + 3 + 2 * q.m + 1 + 1 + i by omega, c2 i (by omega)]
      simp (disch := omega) only [update_of_ne]
      rw [f1 _ (by omega) (by omega) (by omega) (by omega)]
      simp (disch := omega) only [update_of_ne]
      exact hF i hi
    · intro j hj hjV
      rw [hm] at hj
      rw [f2 _ (by omega) (by omega) (by omega) (Or.inr (by omega))]
      simp (disch := omega) only [update_of_ne]
      rw [f1 _ (by omega) (by omega) (by omega) (by omega)]
      simp (disch := omega) only [update_of_ne]
      exact hz _ (by omega)
  · intro a ha hab
    rw [f2 a (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [update_of_ne]
    rw [f1 a (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [update_of_ne]

lemma emem_nil (σ : Regs) (a : ℕ) : EMem σ a [] := fun j hj => by simp at hj

lemma emem_congr {σ σ' : Regs} {a : ℕ} {F : List (ℕ × ℕ)} (h : EMem σ a F)
    (e : ∀ j < 2 * F.length, σ' (a + j) = σ (a + j)) : EMem σ' a F :=
  fun j hj => (e j hj).trans (h j hj)

lemma memOf_bound {I : List ℕ} {V : ℕ} (hL : I.length ≤ V) (h : ∀ a ∈ I, a ≤ V) (j : ℕ) :
    (memOf I j).natAbs ≤ V := by
  unfold memOf
  split_ifs
  · simpa using hL
  · rw [Int.natAbs_natCast, List.getD_eq_getElem?_getD]
    cases hj : I[j - 1]? with
    | none => simp
    | some z => exact h z (List.mem_of_getElem? hj)

end MinDegST.Driver
end

section
set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim MinDegST.Chains Function

lemma inp_le {n k V : ℕ} {E F : List (ℕ × ℕ)} (hn : n ≤ V) (hk : k ≤ V) (hE : E.length ≤ V)
    (hF : F.length ≤ V) (hEn : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hFn : ∀ e ∈ F, e.1 < n ∧ e.2 < n) :
    ∀ a ∈ inp n E k F, a ≤ V := by
  have P : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e.1 < n ∧ e.2 < n) → ∀ a ∈ pairs l, a ≤ V := by
    intro l hl a ha
    simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
    obtain ⟨e, he, ha⟩ := ha
    have := hl e he
    rcases ha with rfl | rfl <;> omega
  intro a ha
  simp only [inp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with (((rfl | rfl) | ha) | (rfl | rfl)) | ha
  exacts [hn, hE, P E hEn a ha, hk, hF, P F hFn a ha]

lemma isHalt_step {P : List Op} {s : St} (h : isHalt P s) : stepOp P s = s := by
  unfold stepOp
  rcases h with h | h <;> rw [h]

lemma halt_stable {P : List Op} {s : St} {t u : ℕ} (h : isHalt P ((stepOp P)^[t] s))
    (htu : t ≤ u) : (stepOp P)^[u] s = (stepOp P)^[t] s := by
  obtain ⟨d, rfl⟩ : ∃ d, u = d + t := ⟨u - t, by omega⟩
  rw [iterate_add_apply]
  exact iterate_fixed (isHalt_step h) d

def callCost (q : Par) : ℕ :=
  (4 * q.P1.length + 48) * (q.B1 + 1) + (4 * q.P2.length + 48) * (q.T2 + 1) + 20

/-- What a call leaves behind. -/
def Called (q : Par) (Has : ℕ → Prop) (k b : ℕ) (F : List (ℕ × ℕ)) (σ' : Regs) : Prop :=
  ∃ s : ℕ → ℤ, (∀ j, (s j).natAbs ≤ q.V) ∧ (σ' 104 = 1 ∨ σ' 104 = 2) ∧
    (σ' 104 = 1 → ∀ j ≤ q.V, σ' (b + j) = s j) ∧
    (Has k → σ' 104 = 1 ∧ ∃ F', Good q.n q.E k F' ∧ Progress q F F' ∧ Shows s F')

lemma call_spec1 {Vo k b : ℕ} {q : Par} {Has : ℕ → Prop} {σ : Regs} {F : List (ℕ × ℕ)}
    {Q : ℕ → Regs → Prop} (H : Hyp q Vo Has)
    (hq : Static q σ) (hb : q.BL ≤ b) (hbV : b + q.V * q.V + 2 * q.V + 2 ≤ Vo)
    (h23 : σ 23 = b) (h24 : σ 24 = (q.n - F.length : ℕ)) (hF : F.length + 2 ≤ q.n)
    (hk : k < q.n) (hG : Good q.n q.E k F)
    (hin : ∀ j ≤ q.V, σ (b + j) = memOf (inp q.n q.E k F) j)
    (hQ : ∀ t σ', t ≤ callCost q → Called q Has k b F σ' →
      (∀ a, a ≠ 37 → (a < 100 ∨ 116 ≤ a) → (a < b ∨ b + q.V < a) → σ' a = σ a) → Q t σ') :
    Runs Vo (callSub q.P1 q.P2) σ Q := by
  have L := lay q
  have hB := H.Bge
  have hVin := H.Vin
  have hm : q.E.length = q.m := rfl
  have hbig := H.bigC
  have hbV' : 116 ≤ b := by omega
  have hmem : ∀ j, (memOf (inp q.n q.E k F) j).natAbs ≤ q.V := by
    refine memOf_bound (by rw [inp_length]; omega)
      (inp_le (by omega) (by omega) (by omega) (by omega) H.Elt
        (fun e he => ⟨(hG.edge e he).1, (hG.edge e he).2.1⟩))
  have hff : (q.n - F.length) * (q.n - F.length) ≤ q.n * q.n :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  refine r_seq (r_copy ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_mul (by
    simp (disch := omega) only [update_of_ne]
    rw [h24, ← Nat.cast_mul, Int.natAbs_natCast]; omega) ?_)
  have em : update (update σ 100 (σ 23)) 106 (update σ 100 (σ 23) 13) 24 *
      update (update σ 100 (σ 23)) 106 (update σ 100 (σ 23) 13) 24
      = (((q.n - F.length) * (q.n - F.length) : ℕ) : ℤ) := by
    simp (disch := omega) only [update_of_ne]
    rw [h24, ← Nat.cast_mul]
  rw [em]
  have e13 : update σ 100 (σ 23) 13 = (q.V : ℤ) := by
    rw [update_of_ne (by omega)]; exact hq.r13
  rw [e13, h23]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update σ 100 (b : ℤ)) 106 (q.V : ℤ)) 37
      (((q.n - F.length) * (q.n - F.length) : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ]
  have g : ∀ a, a ≠ 37 → a ≠ 100 → a ≠ 106 → τ a = σ a := by
    intro a h1 h2 h3
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  have t100 : τ 100 = b := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t106 : τ 106 = q.V := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t37 : τ 37 = (((q.n - F.length) * (q.n - F.length) : ℕ) : ℤ) := by rw [hτ, update_self]
  have t2 : τ 2 = q.n := (g 2 (by omega) (by omega) (by omega)).trans hq.r2
  -- the simulation
  have key : ∀ (T r : ℕ) (P : List Op), T ≤ Vo → σ r = T → (r = 14 ∨ r = 15) →
      (P.length ≤ q.V ∧ ∀ o ∈ P, o.Fits q.V) → ∀ Q' : ℕ → Regs → Prop,
      (∀ t σ', (∀ a, a ≠ 37 → (a < 100 ∨ 116 ≤ a) → (a < b ∨ b + q.V < a) → σ' a = σ a) →
        ((σ' (100 + 4) = 1 ∧ ∃ t0 ≤ T, Halts P q.V ⟨0, memOf (inp q.n q.E k F)⟩ t0 ∧
            (∀ u < t0, ¬ isHalt P ((stepOp P)^[u] ⟨0, memOf (inp q.n q.E k F)⟩)) ∧
            t ≤ (4 * P.length + 48) * (t0 + 1) + 6 ∧
            ∀ j ≤ q.V, σ' (b + j) = ((stepOp P)^[t0] ⟨0, memOf (inp q.n q.E k F)⟩).mem j) ∨
          (σ' (100 + 4) = 2 ∧ (¬ ∃ t0 ≤ T, Halts P q.V ⟨0, memOf (inp q.n q.E k F)⟩ t0) ∧
            t ≤ (4 * P.length + 48) * (T + 1) + 6)) → Q' t σ') →
      Runs Vo (.seq (.copy 105 r) (sim 100 P)) τ Q' := by
    intro T r P hT hr hr' hfit Q' hQ'
    refine r_seq (r_copy ?_)
    have er : τ r = (T : ℤ) := by
      rw [g r (by omega) (by omega) (by omega)]; exact hr
    rw [er]
    refine r_mono (sim_spec (R := 100) (b := b) (V := q.V) (P := P) (T := T) (by omega)
      (by omega) hfit.1 hfit.2 hT (memOf (inp q.n q.E k F)) hmem _
      ((update_of_ne (by omega) _ _).trans t100)
      ((update_of_ne (by omega) _ _).trans t106) (update_self _ _ _)
      (fun j hj => by
        rw [update_of_ne (by omega), g _ (by omega) (by omega) (by omega)]; exact hin j hj))
      (fun t σ' h => ?_)
    obtain ⟨hfr, h⟩ := h
    refine hQ' _ _ (fun a h1 h2 h3 => ?_) ?_
    · rw [hfr a (by omega), update_of_ne (by omega)]
      exact g a h1 (by omega) (by omega)
    · rcases h with ⟨h1, t0, ht0, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, t0, ht0, h2, h3, by omega, h5⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
  refine r_ifle (fun c => ?_) (fun c => ?_)
  · -- second subroutine
    rw [t37, t2] at c
    have hfn : (q.n - F.length) * (q.n - F.length) ≤ q.n := by exact_mod_cast c
    refine key q.T2 15 q.P2 H.T2le hq.r15 (Or.inr rfl) H.fit2 _ (fun t σ' fr h => ?_)
    have cost : ∀ t0, t0 ≤ q.T2 → t ≤ (4 * q.P2.length + 48) * (t0 + 1) + 6 →
        1 + (1 + (1 + t + 1)) ≤ callCost q := by
      intro t0 ht0 ht
      have : (4 * q.P2.length + 48) * (t0 + 1) ≤ (4 * q.P2.length + 48) * (q.T2 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      unfold callCost; omega
    have prog : Has k → ∃ t1 ≤ q.T2, Halts q.P2 q.V ⟨0, memOf (inp q.n q.E k F)⟩ t1 ∧
        ∃ F', Good q.n q.E k F' ∧ Progress q F F' ∧
          Shows ((stepOp q.P2)^[t1] ⟨0, memOf (inp q.n q.E k F)⟩).mem F' := by
      intro hh
      obtain ⟨t1, ht1, hhalt, F', hG', hlen, hn', hS⟩ := H.sub2 k F hk hG hF hh
      refine ⟨t1, ht1, hhalt, F', hG', ⟨by omega, hn', ?_⟩, hS⟩
      rw [hlen, Nat.add_sub_cancel_left, Nat.mul_one]
      exact le_trans hfn (Nat.le_mul_of_pos_left _ H.C1)
    rcases h with ⟨h1, t0, ht0, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
    · refine hQ _ _ (cost t0 ht0 h4) ⟨_, h2.2 t0 le_rfl, Or.inl h1, fun _ => h5, fun hh => ?_⟩ fr
      obtain ⟨t1, _, hhalt, F', hG', hP, hS⟩ := prog hh
      have ht : t0 ≤ t1 := not_lt.mp fun hc => h3 t1 hc hhalt.1
      rw [halt_stable h2.1 ht] at hS
      exact ⟨h1, F', hG', hP, hS⟩
    · refine hQ _ _ (cost q.T2 le_rfl h3)
        ⟨fun _ => 0, fun _ => by simp, Or.inr h1, fun c => ?_, fun hh => ?_⟩ fr
      · rw [h1] at c; exact absurd c (by norm_num)
      · obtain ⟨t1, ht1, hhalt, _⟩ := prog hh
        exact absurd ⟨t1, ht1, hhalt⟩ h2
  · -- first subroutine
    refine key q.T1 14 q.P1 H.T1le hq.r14 (Or.inl rfl) H.fit1 _ (fun t σ' fr h => ?_)
    obtain ⟨t1, ht1, ht1B, hhalt, hout⟩ := H.sub1 k F hk hG hF
    rcases h with ⟨h1, t0, ht0, h2, h3, h4, h5⟩ | ⟨_, h2, _⟩
    swap
    · exact absurd ⟨t1, ht1, hhalt⟩ h2
    have ht : t0 ≤ t1 := not_lt.mp fun hc => h3 t1 hc hhalt.1
    have cost : 1 + (1 + (1 + t + 2)) ≤ callCost q := by
      have : (4 * q.P1.length + 48) * (t0 + 1) ≤ (4 * q.P1.length + 48) * (q.B1 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      unfold callCost; omega
    refine hQ _ _ cost ⟨_, h2.2 t0 le_rfl, Or.inl h1, fun _ => h5, fun hh => ?_⟩ fr
    obtain ⟨F', hG', hl1, hl2, hpr, hS⟩ := hout hh
    rw [halt_stable h2.1 ht] at hS
    exact ⟨h1, F', hG', ⟨hl1, hl2, hpr⟩, hS⟩

/-- The state between two iterations of a trial. -/
structure TInv (q : Par) (Has : ℕ → Prop) (k J0 : ℕ) (σ0 σ : Regs) (F : List (ℕ × ℕ)) (j : ℕ) :
    Prop where
  good : Good q.n q.E k F
  e : σ 21 = F.length
  fmem : EMem σ q.FC F
  len : F.length + 1 ≤ q.n
  jle : j ≤ q.J1
  b : σ 23 = (q.BL + (J0 + j) * (q.V + 1) : ℕ)
  zero : ∀ a, q.BL + (J0 + j) * (q.V + 1) ≤ a → σ a = 0
  keep : ∀ a, KeepT q a → σ a = σ0 a
  state : (σ 28 = 1 ∧ σ 22 = 1 ∧ F.length + 2 ≤ q.n ∧ j * (q.n - F.length) ≤ q.C * q.n ∧
      j + min (q.n - F.length) (Nat.sqrt q.n + 1) ≤ q.J1) ∨
    (σ 28 = 0 ∧ ((σ 22 = 1 ∧ F.length + 1 = q.n) ∨ (σ 22 = 0 ∧ ¬ Has k)))

/-- The potential argument: the number of calls of one trial. -/
lemma progress_calls {C n s f f' j J : ℕ} (hC : 1 ≤ C) (hs : n < (s + 1) * (s + 1))
    (hJ : J = (C + 1) * (s + 1)) (hff : f' < f) (hjf : j * f ≤ C * n)
    (hj : j + min f (s + 1) ≤ J) (hp : f * f ≤ C * n * (f - f')) (hf' : 1 ≤ f') :
    (j + 1) * f' ≤ C * n ∧ (j + 1) + min f' (s + 1) ≤ J := by
  have h1 : (j + 1) * f' ≤ C * n := by
    refine Nat.le_of_mul_le_mul_right (c := f) ?_ (by omega)
    have a : j * f * f' ≤ C * n * f' := Nat.mul_le_mul_right _ hjf
    have b : f' * f ≤ f * f := Nat.mul_le_mul_right _ hff.le
    have c : C * n * (f - f') + C * n * f' = C * n * f := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hff.le]
    have e : (j + 1) * f' * f = j * f * f' + f' * f := by ring
    omega
  refine ⟨h1, ?_⟩
  have hJ' : J = C * (s + 1) + (s + 1) := by rw [hJ]; ring
  have hCm : C * n < C * ((s + 1) * (s + 1)) := Nat.mul_lt_mul_of_pos_left hs (by omega)
  rw [← Nat.mul_assoc] at hCm
  by_cases c : s + 1 ≤ f'
  · rw [min_eq_right c]
    have a : (j + 1) * (s + 1) ≤ (j + 1) * f' := Nat.mul_le_mul_left _ c
    have : j + 1 < C * (s + 1) := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans a h1) hCm)
    omega
  · rw [min_eq_left (by omega)]
    by_cases d : f ≤ s + 1
    · rw [min_eq_left d] at hj; omega
    · have a : j * (s + 1) ≤ j * f := Nat.mul_le_mul_left _ (by omega)
      have : j < C * (s + 1) := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans a hjf) hCm)
      omega

set_option maxHeartbeats 2000000 in
lemma trial_step {Vo k J0 j : ℕ} {q : Par} {Has : ℕ → Prop} {σ0 σ : Regs} {F : List (ℕ × ℕ)}
    (H : Hyp q Vo Has) (hq0 : Static q σ0) (hk : k < q.n) (h20 : σ0 20 = k)
    (hJ : J0 + q.J1 ≤ q.Jmax) (I : TInv q Has k J0 σ0 σ F j) (hgo : σ 28 = 1) :
    Runs Vo (trialBody q.P1 q.P2) σ (fun t σ' => t ≤ q.Cit ∧
      ∃ F', j < q.J1 ∧ TInv q Has k J0 σ0 σ' F' (j + 1)) := by
  have L := lay q
  have hB := H.Bge
  have hVin := H.Vin
  have hbig := H.bigC
  have hbig' := H.big
  have hn2 := H.n2
  rcases I.state with ⟨_, h22, hF2, hjf, hmin⟩ | ⟨h, _⟩
  swap
  · rw [hgo] at h; exact absurd h (by norm_num)
  have hs1 : 1 ≤ Nat.sqrt q.n := Nat.le_sqrt.2 (by omega)
  have hjJ : j < q.J1 := by
    have : 2 ≤ min (q.n - F.length) (Nat.sqrt q.n + 1) := le_min (by omega) (by omega)
    omega
  have hkeep : ∀ a, KeepT q a → σ a = σ0 a := I.keep
  have hq : Static q σ := static_congr hq0 (fun a ha => hkeep a (by
    unfold IsStatic at ha; unfold KeepT; omega))
  have h20' : σ 20 = k := (hkeep 20 (by unfold KeepT; omega)).trans h20
  obtain ⟨b, hbdef⟩ : ∃ b, b = q.BL + (J0 + j) * (q.V + 1) := ⟨_, rfl⟩
  have h23 : σ 23 = b := hbdef ▸ I.b
  have hzero : ∀ a, b ≤ a → σ a = 0 := hbdef ▸ I.zero
  have hbBL : q.BL ≤ b := by omega
  have hbnext : b + (q.V + 1) = q.BL + (J0 + (j + 1)) * (q.V + 1) := by
    rw [hbdef]; ring
  have hbmax : b + (q.V + 1) ≤ q.BL + (q.Jmax + 2) * (q.V + 1) := by
    rw [hbnext]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hbV : b + q.V * q.V + 2 * q.V + 2 ≤ Vo := by omega
  have h3 := hq.r3
  have h2 := hq.r2
  refine r_seq (r_subN q.n F.length h2 I.e (by omega) (by omega) ?_)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update σ 24 ((q.n - F.length : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ]
  have g : ∀ a, a ≠ 24 → τ a = σ a := fun a h => by rw [hτ, update_of_ne h]
  have hqτ : Static q τ := static_congr hq (fun a ha => g a (by unfold IsStatic at ha; omega))
  refine r_seq (build_spec (b := b) (k := k) (F := F) hqτ (by omega) hVin
    ((g 20 (by omega)).trans h20') ((g 21 (by omega)).trans I.e) ((g 23 (by omega)).trans h23)
    (emem_congr I.fmem (fun x hx => g _ (by omega))) (by omega) hbBL hbV
    (fun a ha => (g a (by omega)).trans (hzero a ha)) (fun t1 σ1 ht1 hin fr1 => ?_))
  have k1 : ∀ a, (a < 30 ∨ 37 ≤ a) → (a < b ∨ b + q.V < a) → a ≠ 24 → σ1 a = σ a :=
    fun a h1 h2' h3' => (fr1 a h1 h2').trans (g a h3')
  have hq1 : Static q σ1 := static_congr hqτ (fun a ha => by
    unfold IsStatic at ha; exact fr1 a (by omega) (by omega))
  have y24 : σ1 24 = (q.n - F.length : ℕ) := by
    rw [fr1 24 (by omega) (by omega), hτ, update_self]
  refine r_seq (call_spec1 (b := b) (k := k) (F := F) H hq1 hbBL hbV
    ((k1 23 (by omega) (by omega) (by omega)).trans h23) y24 hF2 hk I.good hin
    (fun t2 σ2 ht2 hC fr2 => ?_))
  have k2 : ∀ a, (a < 30 ∨ (38 ≤ a ∧ a < 100) ∨ 116 ≤ a) → (a < b ∨ b + q.V < a) → a ≠ 24 →
      σ2 a = σ a := fun a h1 h2' h3' =>
    (fr2 a (by omega) (by omega) h2').trans (k1 a (by omega) h2' h3')
  have hq2 : Static q σ2 := static_congr hq1 (fun a ha => by
    unfold IsStatic at ha; exact fr2 a (by omega) (by omega) (by omega))
  have z24 : σ2 24 = (q.n - F.length : ℕ) := (fr2 24 (by omega) (by omega) (by omega)).trans y24
  have z21 : σ2 21 = F.length := (k2 21 (by omega) (by omega) (by omega)).trans I.e
  have z22 : σ2 22 = 1 := (k2 22 (by omega) (by omega) (by omega)).trans h22
  have z23 : σ2 23 = b := (k2 23 (by omega) (by omega) (by omega)).trans h23
  have z20 : σ2 20 = k := (k2 20 (by omega) (by omega) (by omega)).trans h20'
  have zF : EMem σ2 q.FC F := emem_congr I.fmem (fun x hx => k2 _ (by omega) (by omega) (by omega))
  obtain ⟨s, hsV, h104, hblk, hprog⟩ := hC
  -- verification
  have hver : Runs Vo verify σ2 (fun t σ' => t ≤ vcost q + 2 ∧
      (∃ s', Verified q k F s' σ2 σ' ∧
        (Has k → ∃ F', Good q.n q.E k F' ∧ Progress q F F' ∧ Shows s' F')) ∧
      (∀ a, a ≠ 21 → a ≠ 22 → (a < 30 ∨ 100 ≤ a) → (a < q.PA ∨ q.BS ≤ a) → σ' a = σ2 a)) := by
    have z3 : σ2 3 = ((1 : ℕ) : ℤ) := hq2.r3
    refine r_ifle (fun c => ?_) (fun c => ?_)
    · rw [z3] at c
      have e1 : σ2 104 = 1 := by
        rcases h104 with h | h
        · exact h
        · rw [h] at c; norm_num at c
      refine check_spec (k := k) (b := b) (F := F) (s := s) hq2 (by omega) hVin hbBL
        (by
          have : q.V + 4 ≤ q.V * q.V + 2 * q.V + 4 := by omega
          have : b + (q.V + 1) + q.V * q.V + 2 * q.V + 2 ≤ Vo := by omega
          have : 2 ≤ q.V := by omega
          omega) hbig z20 z21 z22 z23 z24 hF2 (hblk e1) hsV (fun t σ' ht hv fr => ?_)
      exact ⟨by omega, ⟨s, hv, fun hh => (hprog hh).2⟩, fr⟩
    · rw [z3] at c
      have e2 : σ2 104 = 2 := by
        rcases h104 with h | h
        · rw [h] at c; norm_num at c
        · exact h
      have hh : ¬ Has k := fun hh => by
        have := (hprog hh).1
        rw [e2] at this; norm_num at this
      refine r_const (show (0:ℤ).natAbs ≤ Vo by simp) ⟨by unfold vcost; omega,
        ⟨fun _ => 0, Or.inr ⟨by simp, ?_, ?_, ?_⟩, fun h => absurd h hh⟩,
        fun a _ h _ _ => update_of_ne h _ _⟩
      · rw [update_of_ne (by omega)]
      · intro x hx; rw [update_of_ne (by omega)]
      · rintro ⟨F', _, hP, hS⟩
        have : (0 : ℤ) = ((2 * F'.length : ℕ) : ℤ) := hS.1
        have := hP.1
        omega
  refine r_seq (r_mono hver (fun t3 σ3 h => ?_))
  obtain ⟨ht3, ⟨s', hV, hprog'⟩, fr3⟩ := h
  have k3 : ∀ a, a ≠ 21 → a ≠ 22 → (a < 30 ∨ 116 ≤ a) → (a < b ∨ b + q.V < a) →
      a ≠ 24 → (a < q.PA ∨ q.BS ≤ a) → σ3 a = σ a := fun a h1 h2' h3' h4 h5 h6 =>
    (fr3 a h1 h2' (by omega) h6).trans (k2 a (by omega) h4 h5)
  have w23 : σ3 23 = b := (fr3 23 (by omega) (by omega) (by omega) (by omega)).trans z23
  have w17 : σ3 17 = (q.V + 1 : ℕ) := (k3 17 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans hq.r17
  refine r_seq (r_addN b (q.V + 1) w23 w17 (by omega) ?_)
  obtain ⟨τ4, hτ4⟩ : ∃ τ4, τ4 = update σ3 23 ((b + (q.V + 1) : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ4]
  have g4 : ∀ a, a ≠ 23 → τ4 a = σ3 a := fun a h => by rw [hτ4, update_of_ne h]
  have hcost : ∀ t4, t4 ≤ 8 → 1 + (t1 + (t2 + (t3 + (1 + t4)))) ≤ q.Cit := by
    intro t4 ht4
    have e : q.n * (Nat.size q.n + 2) = q.n * Nat.size q.n + 2 * q.n := by ring
    have e' : q.n * (16 * Nat.size q.n + 150) = 16 * (q.n * Nat.size q.n) + 150 * q.n := by ring
    unfold Par.Cit
    unfold callCost at ht2
    unfold vcost at ht3
    omega
  -- the new forest
  obtain ⟨F', e', hF', hG', hlen', h22'⟩ : ∃ F', σ3 21 = (F'.length : ℤ) ∧ EMem σ3 q.FC F' ∧
      Good q.n q.E k F' ∧ F'.length + 1 ≤ q.n ∧
      ((σ3 22 = 1 ∧ Progress q F F') ∨ (σ3 22 = 0 ∧ ¬ Has k)) := by
    rcases hV with ⟨h1, F', hG, hP, he, hm⟩ | ⟨h1, he, hm, hno⟩
    · exact ⟨F', he, hm, hG, hP.2.1, Or.inl ⟨h1, hP⟩⟩
    · refine ⟨F, he.trans z21, emem_congr zF (fun x hx => hm x (by omega)), I.good, I.len,
        Or.inr ⟨h1, fun hh => ?_⟩⟩
      obtain ⟨F', hG, hP, hS⟩ := hprog' hh
      exact hno ⟨F', hG, hP, hS⟩
  -- the new state, given the flag
  have mk : ∀ σ5 : Regs, (∀ a, a ≠ 28 → a ≠ 33 → σ5 a = τ4 a) →
      ((σ5 28 = 1 ∧ σ5 22 = 1 ∧ F'.length + 2 ≤ q.n ∧ (j + 1) * (q.n - F'.length) ≤ q.C * q.n ∧
          (j + 1) + min (q.n - F'.length) (Nat.sqrt q.n + 1) ≤ q.J1) ∨
        (σ5 28 = 0 ∧ ((σ5 22 = 1 ∧ F'.length + 1 = q.n) ∨ (σ5 22 = 0 ∧ ¬ Has k)))) →
      TInv q Has k J0 σ0 σ5 F' (j + 1) := by
    intro σ5 fr5 st
    have g5 : ∀ a, a ≠ 23 → a ≠ 28 → a ≠ 33 → σ5 a = σ3 a := fun a h1 h2' h3' =>
      (fr5 a h2' h3').trans (g4 a h1)
    refine ⟨hG', (g5 21 (by omega) (by omega) (by omega)).trans e',
      emem_congr hF' (fun x hx => g5 _ (by omega) (by omega) (by omega)), hlen', by omega,
      ?_, ?_, ?_, st⟩
    · rw [fr5 23 (by omega) (by omega), hτ4, update_self, hbnext]
    · intro a ha
      rw [← hbnext] at ha
      have h1 : 116 ≤ a ∧ b + q.V < a ∧ q.BS ≤ a ∧ b ≤ a := by
        clear fr5 fr3 k2 k3 fr2 hbig hbig' hbV hbmax hJ hcost
        omega
      obtain ⟨h1, h2', h3', h4⟩ := h1
      have n : ∀ c, c < 116 → a ≠ c := fun c hc => Nat.ne_of_gt (Nat.lt_of_lt_of_le hc h1)
      rw [g5 a (n 23 (by norm_num)) (n 28 (by norm_num)) (n 33 (by norm_num)),
        fr3 a (n 21 (by norm_num)) (n 22 (by norm_num)) (Or.inr (le_trans (by norm_num) h1))
          (Or.inr h3'),
        k2 a (Or.inr (Or.inr h1)) (Or.inr h2') (n 24 (by norm_num))]
      exact hzero a h4
    · intro a ha
      have h1 : a ≠ 21 ∧ a ≠ 22 ∧ a ≠ 23 ∧ a ≠ 24 ∧ a ≠ 28 ∧ a ≠ 33 ∧ (a < 30 ∨ 116 ≤ a) ∧
          (a < b ∨ b + q.V < a) ∧ (a < q.PA ∨ q.BS ≤ a) := by
        clear fr5 fr3 k2 k3 fr2 hbig hbig' hbV hbmax hJ hcost
        unfold KeepT at ha
        omega
      obtain ⟨n21, n22, n23, n24, n28, n33, c1, c2, c3⟩ := h1
      rw [g5 a n23 n28 n33, k3 a n21 n22 c1 c2 n24 c3]
      exact hkeep a ha
  -- the loop flag
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  obtain ⟨τ5, hτ5⟩ : ∃ τ5, τ5 = update τ4 28 (0 : ℤ) := ⟨_, rfl⟩
  rw [← hτ5]
  have g5 : ∀ a, a ≠ 28 → τ5 a = τ4 a := fun a h => by rw [hτ5, update_of_ne h]
  have v28 : τ5 28 = 0 := by rw [hτ5, update_self]
  have v22 : τ5 22 = σ3 22 := (g5 22 (by omega)).trans (g4 22 (by omega))
  have v5 : τ5 5 = ((0 : ℕ) : ℤ) := by
    rw [g5 5 (by omega), g4 5 (by omega), k3 5 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hq.r5
  rcases h22' with ⟨h1, hP⟩ | ⟨h1, hno⟩
  swap
  · refine r_ifle (fun _ => r_skip ⟨hcost _ (by omega), F', hjJ, mk τ5 (fun a h _ => g5 a h)
      (Or.inr ⟨v28, Or.inr ⟨v22.trans h1, hno⟩⟩)⟩) (fun c => absurd (by rw [v22, h1, v5]; simp) c)
  refine r_ifle (fun c => absurd c (by rw [v22, h1, v5]; simp)) (fun _ => ?_)
  have v21 : τ5 21 = F'.length := by rw [g5 21 (by omega), g4 21 (by omega)]; exact e'
  have v3 : τ5 3 = ((1 : ℕ) : ℤ) := by
    rw [g5 3 (by omega), g4 3 (by omega), k3 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact h3
  have v2 : τ5 2 = q.n := by
    rw [g5 2 (by omega), g4 2 (by omega), k3 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact h2
  refine r_seq (r_addN F'.length 1 v21 v3 (by omega) ?_)
  refine r_seq (r_addN (F'.length + 1) 1 (update_self _ _ _)
    (by rw [update_of_ne (by omega)]; exact v3) (by omega) ?_)
  simp only [update_idem]
  obtain ⟨τ6, hτ6⟩ : ∃ τ6, τ6 = update τ5 33 ((F'.length + 1 + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ6]
  have g6 : ∀ a, a ≠ 33 → τ6 a = τ5 a := fun a h => by rw [hτ6, update_of_ne h]
  have x33 : τ6 33 = ((F'.length + 1 + 1 : ℕ) : ℤ) := by rw [hτ6, update_self]
  have x2 : τ6 2 = q.n := (g6 2 (by omega)).trans v2
  refine r_ifle (fun c => ?_) (fun c => ?_)
  · rw [x33, x2] at c
    have hF2' : F'.length + 2 ≤ q.n := by
      have : F'.length + 1 + 1 ≤ q.n := by exact_mod_cast c
      omega
    refine r_const (show (1:ℤ).natAbs ≤ Vo by simp; omega) ⟨hcost _ (by omega), F', hjJ,
      mk _ (fun a h h' => by rw [update_of_ne h, g6 a h', g5 a h]) (Or.inl ⟨by simp, ?_, hF2', ?_⟩)⟩
    · rw [update_of_ne (by omega), g6 22 (by omega)]; exact v22.trans h1
    · obtain ⟨p1, p2, p3⟩ := hP
      refine progress_calls (f := q.n - F.length) H.C1 (Nat.lt_succ_sqrt q.n) rfl (by omega) hjf
        hmin ?_ (by omega)
      rw [show q.n - F.length - (q.n - F'.length) = F'.length - F.length by omega]
      exact p3
  · rw [x33, x2] at c
    have hlast : F'.length + 1 = q.n := by
      have : ¬ F'.length + 1 + 1 ≤ q.n := fun h => c (by exact_mod_cast h)
      omega
    refine r_skip ⟨hcost _ (by omega), F', hjJ, mk τ6 (fun a h h' => by rw [g6 a h', g5 a h])
      (Or.inr ⟨(g6 28 (by omega)).trans v28, Or.inl ⟨?_, hlast⟩⟩)⟩
    rw [g6 22 (by omega)]; exact v22.trans h1

theorem chk_trial_spec {Vo k J0 : ℕ} {q : Par} {Has : ℕ → Prop} {σ : Regs} {Q : ℕ → Regs → Prop}
    (H : Hyp q Vo Has) (hq : Static q σ) (hk : k < q.n) (h20 : σ 20 = k)
    (hJ : J0 + q.J1 ≤ q.Jmax) (h23 : σ 23 = (q.BL + J0 * (q.V + 1) : ℕ))
    (hz : ∀ a, q.BL + J0 * (q.V + 1) ≤ a → σ a = 0)
    (hQ : ∀ t σ', t ≤ q.Ctrial → (∀ a, KeepT q a → σ' a = σ a) →
      (∃ J, J ≤ J0 + q.J1 ∧ σ' 23 = ((q.BL + J * (q.V + 1) : ℕ) : ℤ) ∧
        ∀ a, q.BL + J * (q.V + 1) ≤ a → σ' a = 0) →
      ((σ' 22 = 1 ∧ ∃ F, Good q.n q.E k F ∧ F.length + 1 = q.n ∧ σ' 21 = (F.length : ℤ) ∧
          EMem σ' q.FC F) ∨ (σ' 22 = 0 ∧ ¬ Has k)) → Q t σ') :
    Runs Vo (trial q.P1 q.P2) σ Q := by
  have L := lay q
  have hbig := H.bigC
  have hn2 := H.n2
  have hBge := H.Bge
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_seq (r_const (show (1:ℤ).natAbs ≤ Vo by simp; omega) ?_)
  refine r_seq (r_const (show (1:ℤ).natAbs ≤ Vo by simp; omega) ?_)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update σ 21 (0 : ℤ)) 22 (1 : ℤ)) 28 (1 : ℤ) :=
    ⟨_, rfl⟩
  rw [← hτ]
  have g : ∀ a, a ≠ 21 → a ≠ 22 → a ≠ 28 → τ a = σ a := by
    intro a h1 h2 h3
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  have t5 : τ 5 = ((0 : ℕ) : ℤ) := (g 5 (by omega) (by omega) (by omega)).trans hq.r5
  have hs1 : 1 ≤ Nat.sqrt q.n := Nat.le_sqrt.2 (by omega)
  refine r_whileP (fun p τ' => ∃ F j, TInv q Has k J0 σ τ' F j ∧
    (q.J1 - j) * (q.Cit + 2) ≤ p) (q.J1 * (q.Cit + 2)) ?_ ?_ ?_
  · refine ⟨[], 0, ⟨good_nil _ _ _, ?_, emem_nil _ _, by simp; omega, Nat.zero_le _, ?_, ?_, ?_,
      Or.inl ⟨?_, ?_, by simp; omega, by simp, ?_⟩⟩, by simp⟩
    · rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]; rfl
    · rw [g 23 (by omega) (by omega) (by omega)]; simpa using h23
    · intro a ha
      rw [g a (by omega) (by omega) (by omega)]; exact hz a (by simpa using ha)
    · intro a ha
      unfold KeepT at ha
      exact g a (by omega) (by omega) (by omega)
    · rw [hτ, update_self]
    · rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
    · have : Nat.sqrt q.n + 1 ≤ q.J1 := Nat.le_mul_of_pos_left _ (by omega)
      simp only [Nat.zero_add]
      exact le_trans (min_le_right _ _) this
  · rintro p τ' ⟨F, j, I, hp⟩ hlt
    have hq' : Static q τ' := static_congr hq (fun a ha => I.keep a (by
      unfold IsStatic at ha; unfold KeepT; omega))
    have hgo : τ' 28 = 1 := by
      rcases I.state with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · rw [h, hq'.r5] at hlt; simp at hlt
    refine r_mono (trial_step H hq hk h20 hJ I hgo) (fun t σ' h => ?_)
    obtain ⟨ht, F', hj, I'⟩ := h
    refine ⟨(q.J1 - (j + 1)) * (q.Cit + 2), ⟨F', j + 1, I', le_rfl⟩, ?_⟩
    have e : q.J1 - j = (q.J1 - (j + 1)) + 1 := by omega
    rw [e, add_mul, one_mul] at hp
    omega
  · rintro t p τ' ⟨F, j, I, hp⟩ hnlt ht
    have hq' : Static q τ' := static_congr hq (fun a ha => I.keep a (by
      unfold IsStatic at ha; unfold KeepT; omega))
    rcases I.state with ⟨h, _⟩ | ⟨_, hres⟩
    · exact absurd (show τ' 5 < τ' 28 by rw [h, hq'.r5]; simp) hnlt
    refine hQ _ _ ?_ I.keep ⟨J0 + j, by have := I.jle; omega, I.b, I.zero⟩ ?_
    · have e : (q.J1 + 1) * (q.Cit + 2) = q.J1 * (q.Cit + 2) + (q.Cit + 2) := by ring
      unfold Par.Ctrial
      omega
    · rcases hres with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨h1, F, I.good, h2, I.e, I.fmem⟩
      · exact Or.inr h

end MinDegST.Driver
end

theorem solution : type_of% @MinDegST.Driver.chk_trial_spec := @MinDegST.Driver.chk_trial_spec
