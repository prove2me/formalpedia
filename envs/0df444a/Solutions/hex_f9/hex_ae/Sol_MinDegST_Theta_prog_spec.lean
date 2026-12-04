-- Prove2me | solution 1 for MinDegST.Theta.prog_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:22:25.751657+00:00
-- url     : https://prove2.me/submissions/6e326e80-4be8-4c9e-9d32-91761ec45db1

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5d.hex_1c.Def_MinDegST_ThetaProgram
import Theorems.hex_b9.hex_ef.Thm_MinDegST_RAM_relocate_spec
import Theorems.hex_fe.hex_fd.Thm_MinDegST_RAM_writeOut_spec

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem bounded_update {V : ℕ} {σ : Regs} (h : Bounded V σ) (d : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ V) : Bounded V (Function.update σ d v) := by
  intro j
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h j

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

/-- Name the current registers. -/
theorem r_name {V : ℕ} {s : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (h : ∀ τ : Regs, τ = σ → Runs V s τ Q) : Runs V s σ Q := h σ rfl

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

theorem exec_bounded {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    Bounded V σ → Bounded V σ' := by
  induction h with
  | skip σ => exact id
  | const d c σ hv => exact fun hb => bounded_update hb d hv
  | copy d s σ => exact fun hb => bounded_update hb d (hb s)
  | add d a b σ hv => exact fun hb => bounded_update hb d hv
  | sub d a b σ hv => exact fun hb => bounded_update hb d hv
  | mul d a b σ hv => exact fun hb => bounded_update hb d hv
  | div d a b σ hv => exact fun hb => bounded_update hb d hv
  | mod d a b σ hv => exact fun hb => bounded_update hb d hv
  | load d a σ => exact fun hb => bounded_update hb d (hb _)
  | store a s σ => exact fun hb => bounded_update hb _ (hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)
  | ifle_t x y s t σ σ' k _ _ ih => exact ih
  | ifle_f x y s t σ σ' k _ _ ih => exact ih
  | while_done x y body σ _ => exact id
  | while_step x y body σ σ₁ σ₂ k₁ k₂ _ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)

/-- Boundedness of the registers is preserved and may be added to any postcondition. -/
theorem r_bounded {s : Stmt} (hb : Bounded V σ) (h : Runs V s σ Q) :
    Runs V s σ (fun k σ' => Q k σ' ∧ Bounded V σ') := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, h2, exec_bounded h1 hb⟩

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
set_option autoImplicit false

namespace MinDegST.Theta
open MinDegST.RAM Function

/-! ## Linked lists -/

/-- `h` points to a linked list `l`; entry `e < bnd` is encoded as `e + 1`. -/
def LL (σ : Regs) (N W bnd : ℕ) : ℤ → List ℕ → Prop
  | h, [] => h = 0
  | h, w :: t => ∃ e < bnd, h = ((e + 1 : ℕ) : ℤ) ∧ σ (W + e) = (w : ℤ) ∧ LL σ N W bnd (σ (N + e)) t

theorem LL_frame {σ σ' : Regs} {N W bnd bnd' : ℕ} (hb : bnd ≤ bnd')
    (hN : ∀ e < bnd, σ' (N + e) = σ (N + e)) (hW : ∀ e < bnd, σ' (W + e) = σ (W + e)) :
    ∀ (l : List ℕ) (h : ℤ), LL σ N W bnd h l → LL σ' N W bnd' h l := by
  intro l
  induction l with
  | nil => exact fun h hl => hl
  | cons w t ih =>
    rintro h ⟨e, he, h1, h2, h3⟩
    refine ⟨e, by omega, h1, by rw [hW e he]; exact h2, ?_⟩
    rw [hN e he]
    exact ih _ h3

/-! ## The constant registers and the adjacency lists -/

structure Base (n θ m H : ℕ) (A : ℕ → List ℕ) (σ : Regs) : Prop where
  r2 : σ 2 = ((1 : ℕ) : ℤ)
  r3 : σ 3 = (n : ℤ)
  r4 : σ 4 = (θ : ℤ)
  r6 : σ 6 = (H : ℤ)
  r7 : σ 7 = ((H + n : ℕ) : ℤ)
  r8 : σ 8 = ((H + 3 * n : ℕ) : ℤ)
  r9 : σ 9 = ((H + 5 * n : ℕ) : ℤ)
  r10 : σ 10 = ((H + 6 * n : ℕ) : ℤ)
  r11 : σ 11 = ((H + 7 * n : ℕ) : ℤ)
  r12 : σ 12 = ((H + 8 * n : ℕ) : ℤ)
  r13 : σ 13 = ((H + 9 * n + 40 : ℕ) : ℤ)
  r16 : σ 16 = 0
  r17 : σ 17 = ((2 * θ : ℕ) : ℤ)
  adj : ∀ u < n, LL σ (H + n) (H + 3 * n) (2 * m) (σ (H + u)) (A u)

theorem Base.frame {n θ m H : ℕ} {A : ℕ → List ℕ} {σ σ' : Regs} (h : Base n θ m H A σ)
    (hH : 64 ≤ H) (hm : m ≤ n)
    (hk : ∀ a, (a ≤ 13 ∨ a = 16 ∨ a = 17 ∨ (H ≤ a ∧ a < H + 5 * n)) → σ' a = σ a) :
    Base n θ m H A σ' where
  r2 := by rw [hk 2 (by omega)]; exact h.r2
  r3 := by rw [hk 3 (by omega)]; exact h.r3
  r4 := by rw [hk 4 (by omega)]; exact h.r4
  r6 := by rw [hk 6 (by omega)]; exact h.r6
  r7 := by rw [hk 7 (by omega)]; exact h.r7
  r8 := by rw [hk 8 (by omega)]; exact h.r8
  r9 := by rw [hk 9 (by omega)]; exact h.r9
  r10 := by rw [hk 10 (by omega)]; exact h.r10
  r11 := by rw [hk 11 (by omega)]; exact h.r11
  r12 := by rw [hk 12 (by omega)]; exact h.r12
  r13 := by rw [hk 13 (by omega)]; exact h.r13
  r16 := by rw [hk 16 (by omega)]; exact h.r16
  r17 := by rw [hk 17 (by omega)]; exact h.r17
  adj u hu := by
    rw [hk (H + u) (by omega)]
    exact LL_frame (le_refl _) (fun e he => hk _ (by omega)) (fun e he => hk _ (by omega))
      _ _ (h.adj u hu)

/-! ## Facts about rooted orders -/

section rooted
variable {n r : ℕ} {A : ℕ → List ℕ} {T : List ℕ} {par : ℕ → ℕ}

/-- The queue after processing `h` vertices. -/
def Q (A : ℕ → List ℕ) (par : ℕ → ℕ) (r : ℕ) (T : List ℕ) (h : ℕ) : List ℕ :=
  r :: (T.take h).flatMap (ch A par)

theorem Q_prefix (R : Rooted n A r T par) (h : ℕ) : Q A par r T h <+: T := by
  refine ⟨(T.drop h).flatMap (ch A par), ?_⟩
  have e : T = r :: (T.take h ++ T.drop h).flatMap (ch A par) := by
    rw [List.take_append_drop]; exact R.eq
  conv_rhs => rw [e]
  rw [List.flatMap_append]
  rfl

theorem root_mem (R : Rooted n A r T par) : r ∈ T := by
  rw [R.eq]; exact List.mem_cons_self

theorem len_le (R : Rooted n A r T par) : T.length ≤ n := by
  have h : T.toFinset ⊆ Finset.range n := fun v hv =>
    Finset.mem_range.mpr (R.lt v (List.mem_toFinset.mp hv))
  have := Finset.card_le_card h
  rwa [List.toFinset_card_of_nodup R.nodup, Finset.card_range] at this

theorem not_self_child (R : Rooted n A r T par) {v : ℕ} (hv : v ∈ T) : v ∉ ch A par v := by
  intro h
  have h1 := R.par_child v hv v h
  have h2 := (List.mem_filter.mp h).2
  simp [h1] at h2

theorem child_mem (R : Rooted n A r T par) {u w : ℕ} (hu : u ∈ T) (hw : w ∈ ch A par u) :
    w ∈ T := by
  rw [R.eq]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, hu, hw⟩)

/-- A child never precedes its parent. -/
theorem child_later (R : Rooted n A r T par) {i j : ℕ} (hi : i < T.length) (hj : j < T.length)
    (h : T[i] ∈ ch A par T[j]) : j < i := by
  rcases lt_trichotomy j i with h1 | h1 | h1
  · exact h1
  · subst h1
    exact absurd h (not_self_child R (List.getElem_mem _))
  · exact absurd h (List.pairwise_iff_getElem.mp R.order i j hi hj h1)

theorem lt_Q_length (R : Rooted n A r T par) {h : ℕ} (hh : h < T.length) :
    h < (Q A par r T h).length := by
  have hmem : T[h] ∈ Q A par r T h := by
    obtain ⟨s, hs⟩ := Q_prefix R h
    have e : s = (T.drop h).flatMap (ch A par) := by
      have e : T = r :: (T.take h ++ T.drop h).flatMap (ch A par) := by
        rw [List.take_append_drop]; exact R.eq
      rw [List.flatMap_append] at e
      exact List.append_cancel_left (hs.trans e)
    have : T[h] ∈ Q A par r T h ++ s := by rw [hs]; exact List.getElem_mem _
    rcases List.mem_append.mp this with h1 | h1
    · exact h1
    · rw [e, List.mem_flatMap] at h1
      obtain ⟨u, hu, hc⟩ := h1
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [List.getElem_drop] at hc
      have hj' : h + j < T.length := by rw [List.length_drop] at hj; omega
      have := child_later R hh hj' hc
      omega
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hmem
  have hp := Q_prefix R h
  have hiT : i < T.length := lt_of_lt_of_le hi hp.length_le
  rw [List.IsPrefix.getElem hp hi] at e
  have := (List.Nodup.getElem_inj_iff R.nodup).mp e
  omega

theorem Q_all (R : Rooted n A r T par) : Q A par r T T.length = T := by
  unfold Q; rw [List.take_length]; exact R.eq.symm

theorem Q_succ {h : ℕ} (hh : h < T.length) :
    Q A par r T (h + 1) = Q A par r T h ++ ch A par T[h] := by
  unfold Q
  rw [List.take_succ_eq_append_getElem hh, List.flatMap_append, List.flatMap_singleton]
  rfl

theorem sum_ch (R : Rooted n A r T par) :
    (T.map fun v => (ch A par v).length).sum + 1 = T.length := by
  conv_rhs => rw [R.eq]
  rw [List.length_cons, List.length_flatMap]

theorem len_adj_le (hnd : ∀ v < n, (A v).Nodup) {v : ℕ} (hv : v < n) :
    (A v).length ≤ (ch A par v).length + 1 := by
  have h := List.length_eq_length_filter_add (l := A v) (fun w => decide (w ≠ par v))
  have h2 : ((A v).filter fun w => !decide (w ≠ par v)).length ≤ 1 := by
    have e : ((A v).filter fun w => !decide (w ≠ par v)) = (A v).filter fun w => w == par v := by
      refine List.filter_congr (fun w _ => ?_)
      by_cases h : w = par v <;> simp [h]
    rw [e, ← List.countP_eq_length_filter]
    exact List.nodup_iff_count_le_one.mp (hnd v hv) (par v)
  unfold ch
  omega

end rooted

/-! ## Breadth-first search -/

/-- The order array holds `q`; parents and initial sizes are set on `q`. -/
structure Mem (n H : ℕ) (par : ℕ → ℕ) (q : List ℕ) (σ : Regs) : Prop where
  lt : ∀ v ∈ q, v < n
  ord : ∀ i (hi : i < q.length), σ (H + 7 * n + i) = (q[i] : ℤ)
  par_ : ∀ v ∈ q, σ (H + 5 * n + v) = (par v : ℤ)
  one : ∀ v ∈ q, σ (H + 6 * n + v) = 1

/-- Registers and cells that a breadth-first search never changes. -/
def KeepB (n H : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a ≤ 21 ∨ (H ≤ a ∧ a < H + 5 * n) ∨ H + 8 * n ≤ a) → σ' a = σ a

section search
variable {n θ m H V r : ℕ} {A : ℕ → List ℕ} {T : List ℕ} {par : ℕ → ℕ}

theorem enqueue_spec (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V) (v w : ℕ) (q : List ℕ)
    (σ : Regs) (b : Base n θ m H A σ) (M : Mem n H par q σ) (h22 : σ 22 = (v : ℤ))
    (h27 : σ 27 = (w : ℤ)) (h29 : σ 29 = (q.length : ℤ)) (hw : w < n) (hv : v < n)
    (hq : q.length < n) (hpw : par w = v) (Qp : ℕ → Regs → Prop)
    (hQ : ∀ σ' : Regs, Mem n H par (q ++ [w]) σ' → σ' 29 = ((q ++ [w]).length : ℤ) →
      (∀ a, a ≠ 24 → a ≠ 29 → (a < H + 5 * n ∨ H + 8 * n ≤ a) → σ' a = σ a) → Qp 7 σ') :
    Runs V enqueue σ Qp := by
  have h2 := b.r2
  have h9 := b.r9
  have h10 := b.r10
  have h11 := b.r11
  unfold enqueue
  refine r_seq (r_addN (H + 7 * n) q.length h11 h29 (by omega) ?_)
  refine r_seq (r_storeN (H + 7 * n + q.length) (w : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h27]) ?_)
  refine r_seq (r_addN (H + 5 * n) w (by simp (disch := omega) only [update_of_ne, h9])
    (by simp (disch := omega) only [update_of_ne, h27]) (by omega) ?_)
  refine r_seq (r_storeN (H + 5 * n + w) (v : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h22]) ?_)
  refine r_seq (r_addN (H + 6 * n) w (by simp (disch := omega) only [update_of_ne, h10])
    (by simp (disch := omega) only [update_of_ne, h27]) (by omega) ?_)
  refine r_seq (r_storeN (H + 6 * n + w) 1 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h2, Nat.cast_one]) ?_)
  refine r_addN q.length 1 (by simp (disch := omega) only [update_of_ne, h29])
    (by simp (disch := omega) only [update_of_ne, h2]) (by omega) ?_
  have hlt : ∀ u ∈ q ++ [w], u < n := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact M.lt u h
    · rw [List.mem_singleton.mp h]; exact hw
  have hold : ∀ u ∈ q ++ [w], u ≠ w → u ∈ q := by
    intro u hu hne
    rcases List.mem_append.mp hu with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hne
  refine hQ _ ⟨hlt, ?_, ?_, ?_⟩ ?_ ?_
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · simp (disch := omega) only [update_of_ne]
      rw [List.getElem_append_left hi']
      exact M.ord i hi'
    · simp (disch := omega) only [update_of_ne, update_self]
      simp
  · intro u hu
    have hun := hlt u hu
    rcases eq_or_ne u w with rfl | hne
    · simp (disch := omega) only [update_of_ne, update_self]
      rw [hpw]
    · simp (disch := omega) only [update_of_ne]
      exact M.par_ u (hold u hu hne)
  · intro u hu
    have hun := hlt u hu
    rcases eq_or_ne u w with rfl | hne
    · simp (disch := omega) only [update_of_ne, update_self]
    · simp (disch := omega) only [update_of_ne]
      exact M.one u (hold u hu hne)
  · rw [update_self, List.length_append, List.length_singleton]
  · intro a a24 a29 ha
    simp (disch := omega) only [update_of_ne]

/-- The inner loop: `d` is the processed prefix of the adjacency list of `v`, `l` the rest. -/
theorem scan_spec (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V) (hm : m ≤ n) (R : Rooted n A r T par)
    (hr : r < n) (j : ℕ) (hj : j < T.length) (σ : Regs) (b : Base n θ m H A σ)
    (M : Mem n H par (Q A par r T j) σ) (h22 : σ 22 = (T[j] : ℤ))
    (h23 : σ 23 = (par T[j] : ℤ)) (h25 : LL σ (H + n) (H + 3 * n) (2 * m) (σ 25) (A T[j]))
    (h29 : σ 29 = ((Q A par r T j).length : ℤ)) :
    Runs V (.whilelt 16 25 scanBody) σ (fun k σ' => k ≤ 17 * (A T[j]).length + 1 ∧
      Mem n H par (Q A par r T (j + 1)) σ' ∧ σ' 29 = ((Q A par r T (j + 1)).length : ℤ) ∧
      (∀ a, (a ≤ 23 ∨ a = 28 ∨ (H ≤ a ∧ a < H + 5 * n) ∨ H + 8 * n ≤ a) → σ' a = σ a)) := by
  obtain ⟨v, hv⟩ : ∃ v, v = T[j] := ⟨_, rfl⟩
  rw [← hv] at h22 h23 h25 ⊢
  have hvT : v ∈ T := hv ▸ List.getElem_mem hj
  have hvn : v < n := R.lt v hvT
  have hTn := len_le R
  have hsucc : Q A par r T (j + 1) = Q A par r T j ++ ch A par v := by rw [Q_succ hj, hv]
  refine r_whileP
    (fun p τ => ∃ d l : List ℕ, A v = d ++ l ∧ p = 17 * l.length ∧
      LL τ (H + n) (H + 3 * n) (2 * m) (τ 25) l ∧
      Mem n H par (Q A par r T j ++ d.filter fun w => w ≠ par v) τ ∧
      τ 29 = ((Q A par r T j ++ d.filter fun w => w ≠ par v).length : ℤ) ∧
      (∀ a, (a ≤ 23 ∨ a = 28 ∨ (H ≤ a ∧ a < H + 5 * n) ∨ H + 8 * n ≤ a) → τ a = σ a))
    (17 * (A v).length)
    ⟨[], A v, rfl, rfl, h25, by simpa using M, by simpa using h29, fun _ _ => rfl⟩ ?_ ?_
  · rintro p τ ⟨d, l, hdl, hp, hll, Mτ, t29, tf⟩ hlt
    have t16 : τ 16 = 0 := by rw [tf 16 (by omega), b.r16]
    cases l with
    | nil =>
      have : τ 25 = 0 := hll
      omega
    | cons w l =>
      obtain ⟨e, he, e25, eval, enext⟩ := hll
      have bτ : Base n θ m H A τ := b.frame hH hm (fun a ha => tf a (by omega))
      have t2 := bτ.r2
      have t7 := bτ.r7
      have t8 := bτ.r8
      have t22 : τ 22 = (v : ℤ) := by rw [tf 22 (by omega), h22]
      have t23 : τ 23 = (par v : ℤ) := by rw [tf 23 (by omega), h23]
      have hQd : Q A par r T j ++ (d ++ [w]).filter (fun w => w ≠ par v) <+: T := by
        refine List.IsPrefix.trans ?_ (Q_prefix R (j + 1))
        rw [hsucc, List.prefix_append_right_inj]
        refine ⟨l.filter fun w => w ≠ par v, ?_⟩
        unfold ch
        rw [← List.filter_append, List.append_assoc, List.singleton_append, ← hdl]
      unfold scanBody
      refine r_seq (r_subN (e + 1) 1 e25 t2 (by omega) (by omega) ?_)
      rw [show e + 1 - 1 = e by omega]
      refine r_seq (r_addN (H + 3 * n) e (by simp (disch := omega) only [update_of_ne, t8])
        (by simp (disch := omega) only [update_self]) (by omega) ?_)
      refine r_seq (r_loadN (H + 3 * n + e) (w : ℤ) (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne, eval]) ?_)
      refine r_seq (r_addN (H + n) e (by simp (disch := omega) only [update_of_ne, t7])
        (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
      refine r_seq (r_loadN (H + n + e) (τ (H + n + e))
        (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne]) ?_)
      refine r_name (fun υ hυ => ?_)
      have u27 : υ 27 = (w : ℤ) := by
        rw [hυ]; simp (disch := omega) only [update_of_ne, update_self]
      have u25 : υ 25 = τ (H + n + e) := by rw [hυ, update_self]
      have uf : ∀ a, a ≠ 24 → a ≠ 25 → a ≠ 26 → a ≠ 27 → υ a = τ a := by
        intro a a1 a2 a3 a4
        rw [hυ]; simp (disch := omega) only [update_of_ne]
      clear hυ
      have Mυ : Mem n H par (Q A par r T j ++ d.filter fun w => w ≠ par v) υ := by
        refine ⟨Mτ.lt, fun i hi => ?_, fun u hu => ?_, fun u hu => ?_⟩
        · rw [uf _ (by omega) (by omega) (by omega) (by omega)]; exact Mτ.ord i hi
        · rw [uf _ (by omega) (by omega) (by omega) (by omega)]; exact Mτ.par_ u hu
        · rw [uf _ (by omega) (by omega) (by omega) (by omega)]; exact Mτ.one u hu
      have u22 : υ 22 = (v : ℤ) := by rw [uf 22 (by omega) (by omega) (by omega) (by omega), t22]
      have u23 : υ 23 = (par v : ℤ) := by
        rw [uf 23 (by omega) (by omega) (by omega) (by omega), t23]
      have u29 : υ 29 = ((Q A par r T j ++ d.filter fun w => w ≠ par v).length : ℤ) := by
        rw [uf 29 (by omega) (by omega) (by omega) (by omega), t29]
      have ull : ∀ χ : Regs, (∀ a, H ≤ a → a < H + 5 * n → χ a = τ a) → χ 25 = τ (H + n + e) →
          LL χ (H + n) (H + 3 * n) (2 * m) (χ 25) l := by
        intro χ hχ h25'
        rw [h25']
        exact LL_frame (le_refl _) (fun e' he' => hχ _ (by omega) (by omega))
          (fun e' he' => hχ _ (by omega) (by omega)) _ _ enext
      have hdl' : A v = (d ++ [w]) ++ l := by rw [hdl, List.append_assoc]; rfl
      -- skipping the parent
      have hskip : w = par v → ∀ (k : ℕ), k ≤ 4 → ∃ p', (∃ d l : List ℕ, A v = d ++ l ∧
          p' = 17 * l.length ∧ LL υ (H + n) (H + 3 * n) (2 * m) (υ 25) l ∧
          Mem n H par (Q A par r T j ++ d.filter fun w => w ≠ par v) υ ∧
          υ 29 = ((Q A par r T j ++ d.filter fun w => w ≠ par v).length : ℤ) ∧
          (∀ a, (a ≤ 23 ∨ a = 28 ∨ (H ≤ a ∧ a < H + 5 * n) ∨ H + 8 * n ≤ a) → υ a = σ a)) ∧
          1 + (1 + (1 + (1 + (1 + k)))) + 2 + p' ≤ p := by
        intro hw k hk
        have ef : (d ++ [w]).filter (fun w => w ≠ par v) = d.filter fun w => w ≠ par v := by
          rw [List.filter_append]; simp [hw]
        refine ⟨17 * l.length, ⟨d ++ [w], l, hdl', rfl,
          ull υ (fun a h1 h2 => uf a (by omega) (by omega) (by omega) (by omega)) u25,
          ef.symm ▸ Mυ, ef.symm ▸ u29, fun a ha => ?_⟩, ?_⟩
        · rw [uf a (by omega) (by omega) (by omega) (by omega)]; exact tf a ha
        · rw [hp, List.length_cons]; omega
      -- enqueueing a child
      have henq : w ≠ par v → Runs V enqueue υ (fun k σ' => k = 7 ∧ ∃ d l : List ℕ,
          A v = d ++ l ∧ (17 * (w :: l).length = p ∧
          (∃ p', p' = 17 * l.length ∧ p' + 17 ≤ p) ) ∧
          LL σ' (H + n) (H + 3 * n) (2 * m) (σ' 25) l ∧
          Mem n H par (Q A par r T j ++ d.filter fun w => w ≠ par v) σ' ∧
          σ' 29 = ((Q A par r T j ++ d.filter fun w => w ≠ par v).length : ℤ) ∧
          (∀ a, (a ≤ 23 ∨ a = 28 ∨ (H ≤ a ∧ a < H + 5 * n) ∨ H + 8 * n ≤ a) → σ' a = σ a) ∧
          p = 17 * l.length + 17) := by
        intro hw
        have ef : (d ++ [w]).filter (fun w => w ≠ par v)
            = (d.filter fun w => w ≠ par v) ++ [w] := by
          rw [List.filter_append]; simp [hw]
        rw [ef, ← List.append_assoc] at hQd
        have hwch : w ∈ ch A par v := by
          unfold ch
          rw [List.mem_filter, hdl]
          simp [hw]
        have hwn : w < n := R.lt w (child_mem R hvT hwch)
        have hqlen : (Q A par r T j ++ d.filter fun w => w ≠ par v).length < n := by
          have := hQd.length_le
          rw [List.length_append, List.length_singleton] at this
          omega
        have bυ : Base n θ m H A υ := bτ.frame hH hm
          (fun a ha => uf a (by omega) (by omega) (by omega) (by omega))
        refine enqueue_spec hH hV v w _ υ bυ Mυ u22 u27 u29 hwn hvn hqlen
          (R.par_child v hvT w hwch) _ (fun χ Mχ χ29 χf => ?_)
        have hp' : p = 17 * l.length + 17 := by rw [hp, List.length_cons]; omega
        refine ⟨rfl, d ++ [w], l, hdl', ⟨by rw [hp], _, rfl, by omega⟩, ?_, ?_, ?_, ?_, hp'⟩
        · refine ull χ (fun a h1 h2 => ?_) ?_
          · rw [χf a (by omega) (by omega) (by omega)]
            exact uf a (by omega) (by omega) (by omega) (by omega)
          · rw [χf 25 (by omega) (by omega) (by omega), u25]
        · rw [ef, ← List.append_assoc]; exact Mχ
        · rw [ef, ← List.append_assoc]; exact χ29
        · intro a ha
          rw [χf a (by omega) (by omega) (by omega),
            uf a (by omega) (by omega) (by omega) (by omega)]
          exact tf a ha
      refine r_ifle ?_ ?_
      · intro h1
        rw [u27, u23] at h1
        refine r_ifle ?_ ?_
        · intro h2
          rw [u27, u23] at h2
          have hw : w = par v := by omega
          refine r_skip ?_
          obtain ⟨p', hI, hk⟩ := hskip hw 2 (by omega)
          exact ⟨p', hI, by omega⟩
        · intro h2
          rw [u27, u23] at h2
          refine r_mono (henq (by omega)) ?_
          rintro k χ ⟨rfl, d', l', e1, _, e3, e4, e5, e6, e7⟩
          exact ⟨17 * l'.length, ⟨d', l', e1, rfl, e3, e4, e5, e6⟩, by omega⟩
      · intro h1
        rw [u27, u23] at h1
        refine r_mono (henq (by omega)) ?_
        rintro k χ ⟨rfl, d', l', e1, _, e3, e4, e5, e6, e7⟩
        exact ⟨17 * l'.length, ⟨d', l', e1, rfl, e3, e4, e5, e6⟩, by omega⟩
  · rintro k p τ ⟨d, l, hdl, hp, hll, Mτ, t29, tf⟩ hnlt hk
    have t16 : τ 16 = 0 := by rw [tf 16 (by omega), b.r16]
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons w l =>
        obtain ⟨e, he, e25, _⟩ := hll
        omega
    subst hl
    rw [List.append_nil] at hdl
    have e : Q A par r T j ++ d.filter (fun w => w ≠ par v) = Q A par r T (j + 1) := by
      rw [hsucc, ← hdl]; rfl
    rw [e] at Mτ t29
    exact ⟨by omega, Mτ, t29, tf⟩

/-- Total potential of the vertices still to be processed. -/
def bpot (A : ℕ → List ℕ) (par : ℕ → ℕ) (l : List ℕ) : ℕ :=
  (l.map fun v => 17 * (ch A par v).length + 27).sum

theorem bpot_eq (R : Rooted n A r T par) : bpot A par T ≤ 44 * T.length := by
  have h := sum_ch R
  have : ∀ l : List ℕ, bpot A par l =
      17 * (l.map fun v => (ch A par v).length).sum + 27 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      unfold bpot at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega
  rw [this]
  omega

theorem bfs_spec (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V) (hm : m ≤ n) (R : Rooted n A r T par)
    (hnd : ∀ v < n, (A v).Nodup) (hr : r < n) (σ : Regs) (b : Base n θ m H A σ)
    (h20 : σ 20 = (r : ℤ)) :
    Runs V bfs σ (fun k σ' => k ≤ 44 * T.length + 10 ∧ Mem n H par T σ' ∧
      σ' 29 = (T.length : ℤ) ∧ KeepB n H σ σ') := by
  have hTn := len_le R
  have h2 := b.r2
  have h3 := b.r3
  have h9 := b.r9
  have h10 := b.r10
  have h11 := b.r11
  have hrT := root_mem R
  unfold bfs
  refine r_seq (r_storeN (H + 7 * n) (r : ℤ) h11 h20 ?_)
  refine r_seq (r_addN (H + 5 * n) r (by simp (disch := omega) only [update_of_ne, h9])
    (by simp (disch := omega) only [update_of_ne, h20]) (by omega) ?_)
  refine r_seq (r_storeN (H + 5 * n + r) (n : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) ?_)
  refine r_seq (r_addN (H + 6 * n) r (by simp (disch := omega) only [update_of_ne, h10])
    (by simp (disch := omega) only [update_of_ne, h20]) (by omega) ?_)
  refine r_seq (r_storeN (H + 6 * n + r) 1 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h2, Nat.cast_one]) ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  refine r_seq (r_constN 1 (by omega) ?_)
  refine r_name (fun τ hτ => ?_)
  have t28 : τ 28 = ((0 : ℕ) : ℤ) := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t29 : τ 29 = ((1 : ℕ) : ℤ) := by rw [hτ, update_self]
  have tkeep : KeepB n H σ τ := by
    intro a ha
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  have Q0 : Q A par r T 0 = [r] := rfl
  have tM : Mem n H par (Q A par r T 0) τ := by
    rw [Q0]
    refine ⟨fun v hv => by rw [List.mem_singleton.mp hv]; exact hr, fun i hi => ?_,
      fun v hv => ?_, fun v hv => ?_⟩
    · have hi0 : i = 0 := by simpa using hi
      subst hi0
      rw [hτ]; simp (disch := omega) only [update_of_ne, add_zero, update_self]
      rfl
    · rw [List.mem_singleton.mp hv, R.par_root, hτ]
      simp (disch := omega) only [update_of_ne, update_self]
    · rw [List.mem_singleton.mp hv, hτ]
      simp (disch := omega) only [update_of_ne, update_self]
  clear hτ
  refine r_mono (Q := fun k σ' => k ≤ bpot A par T + 1 ∧ Mem n H par T σ' ∧
      σ' 29 = (T.length : ℤ) ∧ KeepB n H σ σ') ?_ (fun k σ' h => ?_)
  swap
  · have := bpot_eq R
    exact ⟨by omega, h.2⟩
  refine r_whileP
    (fun p υ => ∃ h ≤ T.length, p = bpot A par (T.drop h) ∧ υ 28 = (h : ℤ) ∧
      υ 29 = ((Q A par r T h).length : ℤ) ∧ Mem n H par (Q A par r T h) υ ∧ KeepB n H σ υ)
    (bpot A par T) ⟨0, by omega, rfl, t28, by rw [t29, Q0]; rfl, tM, tkeep⟩ ?_ ?_
  · rintro p υ ⟨h, hh, hp, u28, u29, uM, uk⟩ hlt
    have hQle := (Q_prefix R h).length_le
    have hhT : h < T.length := by
      rw [u28, u29] at hlt; omega
    have hhQ := lt_Q_length R hhT
    obtain ⟨v, hv⟩ : ∃ v, v = T[h] := ⟨_, rfl⟩
    have hvT : v ∈ T := hv ▸ List.getElem_mem hhT
    have hvn := R.lt v hvT
    have hQv : (Q A par r T h)[h] = v := by rw [hv, List.IsPrefix.getElem (Q_prefix R h) hhQ]
    have hvQ : v ∈ Q A par r T h := hQv ▸ List.getElem_mem hhQ
    have bυ : Base n θ m H A υ := b.frame hH hm (fun a ha => uk a (by omega))
    have u6 := bυ.r6
    have u9 := bυ.r9
    have u11 := bυ.r11
    have uord : υ (H + 7 * n + h) = (v : ℤ) := by rw [uM.ord h hhQ, hQv]
    have upar : υ (H + 5 * n + v) = (par v : ℤ) := uM.par_ v hvQ
    unfold bfsBody
    refine r_seq (r_addN (H + 7 * n) h u11 u28 (by omega) ?_)
    refine r_seq (r_loadN (H + 7 * n + h) (v : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, uord]) ?_)
    refine r_seq (r_addN (H + 5 * n) v (by simp (disch := omega) only [update_of_ne, u9])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 5 * n + v) (par v : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, upar]) ?_)
    refine r_seq (r_addN H v (by simp (disch := omega) only [update_of_ne, u6])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + v) (υ (H + v)) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne]) ?_)
    refine r_name (fun χ hχ => ?_)
    have c22 : χ 22 = (v : ℤ) := by rw [hχ]; simp (disch := omega) only [update_of_ne, update_self]
    have c23 : χ 23 = (par v : ℤ) := by
      rw [hχ]; simp (disch := omega) only [update_of_ne, update_self]
    have c25 : χ 25 = υ (H + v) := by rw [hχ, update_self]
    have cf : ∀ a, a ≠ 22 → a ≠ 23 → a ≠ 24 → a ≠ 25 → χ a = υ a := by
      intro a a1 a2 a3 a4
      rw [hχ]; simp (disch := omega) only [update_of_ne]
    clear hχ
    have bχ : Base n θ m H A χ := bυ.frame hH hm
      (fun a ha => cf a (by omega) (by omega) (by omega) (by omega))
    have cM : Mem n H par (Q A par r T h) χ := by
      refine ⟨uM.lt, fun i hi => ?_, fun u hu => ?_, fun u hu => ?_⟩
      · rw [cf _ (by omega) (by omega) (by omega) (by omega)]; exact uM.ord i hi
      · rw [cf _ (by omega) (by omega) (by omega) (by omega)]; exact uM.par_ u hu
      · rw [cf _ (by omega) (by omega) (by omega) (by omega)]; exact uM.one u hu
    have cll : LL χ (H + n) (H + 3 * n) (2 * m) (χ 25) (A v) := by
      have := bχ.adj v hvn
      rwa [cf (H + v) (by omega) (by omega) (by omega) (by omega), ← c25] at this
    have c29 : χ 29 = ((Q A par r T h).length : ℤ) := by
      rw [cf 29 (by omega) (by omega) (by omega) (by omega), u29]
    refine r_seq (r_mono (scan_spec hH hV hm R hr h hhT χ bχ cM (hv ▸ c22) (hv ▸ c23)
      (hv ▸ cll) c29) ?_)
    rintro k ψ ⟨hk, pM, p29, pf⟩
    rw [← hv] at hk
    have p2 : ψ 2 = ((1 : ℕ) : ℤ) := by rw [pf 2 (by omega), bχ.r2]
    have p28 : ψ 28 = (h : ℤ) := by
      rw [pf 28 (by omega), cf 28 (by omega) (by omega) (by omega) (by omega), u28]
    refine r_addN h 1 p28 p2 (by omega) ?_
    have hlen := len_adj_le (par := par) hnd hvn
    refine ⟨bpot A par (T.drop (h + 1)), ⟨h + 1, by omega, rfl, update_self .., ?_, ?_, ?_⟩, ?_⟩
    · rw [update_of_ne (by omega), p29]
    · refine ⟨pM.lt, fun i hi => ?_, fun u hu => ?_, fun u hu => ?_⟩
      · rw [update_of_ne (by omega)]; exact pM.ord i hi
      · rw [update_of_ne (by omega)]; exact pM.par_ u hu
      · rw [update_of_ne (by omega)]; exact pM.one u hu
    · intro a ha
      rw [update_of_ne (by omega), pf a (by omega),
        cf a (by omega) (by omega) (by omega) (by omega)]
      exact uk a ha
    · have e : bpot A par (T.drop h) = 17 * (ch A par v).length + 27 + bpot A par (T.drop (h + 1)) := by
        rw [List.drop_eq_getElem_cons hhT, hv]
        rfl
      omega
  · rintro k p υ ⟨h, hh, hp, u28, u29, uM, uk⟩ hnlt hk
    have hhT : h = T.length := by
      by_contra hne
      have := lt_Q_length R (show h < T.length by omega)
      rw [u28, u29] at hnlt; omega
    subst hhT
    rw [Q_all R] at uM u29
    exact ⟨by omega, uM, u29, uk⟩

end search

/-! ## Subtree sizes -/

/-- The order, parents and subtree sizes of the tree are in memory. -/
structure Tree (n H : ℕ) (par sz : ℕ → ℕ) (T : List ℕ) (σ : Regs) : Prop where
  ord : ∀ i (hi : i < T.length), σ (H + 7 * n + i) = (T[i] : ℤ)
  par_ : ∀ v ∈ T, σ (H + 5 * n + v) = (par v : ℤ)
  sz_ : ∀ v ∈ T, σ (H + 6 * n + v) = (sz v : ℤ)

theorem Tree.frame {n H : ℕ} {par sz : ℕ → ℕ} {T : List ℕ} {σ σ' : Regs}
    (h : Tree n H par sz T σ) (hT : T.length ≤ n) (hlt : ∀ v ∈ T, v < n)
    (hk : ∀ a, H + 5 * n ≤ a → a < H + 8 * n → σ' a = σ a) : Tree n H par sz T σ' where
  ord i hi := by rw [hk _ (by omega) (by omega)]; exact h.ord i hi
  par_ v hv := by
    have := hlt v hv
    rw [hk _ (by omega) (by omega)]; exact h.par_ v hv
  sz_ v hv := by
    have := hlt v hv
    rw [hk _ (by omega) (by omega)]; exact h.sz_ v hv

def KeepS (n H : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a ≤ 21 ∨ a = 29 ∨ (H ≤ a ∧ a < H + 6 * n) ∨ (H + 7 * n ≤ a ∧ a < H + 8 * n) ∨
    H + 9 * n ≤ a) → σ' a = σ a

/-- The size accumulated at `v` from the children lying in `l`. -/
def acc (A : ℕ → List ℕ) (par sz : ℕ → ℕ) (l : List ℕ) (v : ℕ) : ℕ :=
  1 + (((ch A par v).filter fun w => w ∈ l).map sz).sum

theorem sum_filter_cons {c l : List ℕ} {w : ℕ} (f : ℕ → ℕ) (hc : c.Nodup) (hwc : w ∈ c)
    (hwl : w ∉ l) : ((c.filter fun x => x ∈ w :: l).map f).sum =
      ((c.filter fun x => x ∈ l).map f).sum + f w := by
  induction c with
  | nil => simp at hwc
  | cons a c ih =>
    rw [List.nodup_cons] at hc
    rcases List.mem_cons.mp hwc with rfl | h
    · have e : (c.filter fun x => x ∈ w :: l) = c.filter fun x => x ∈ l := by
        refine List.filter_congr (fun x hx => ?_)
        have : x ≠ w := fun h => hc.1 (h ▸ hx)
        simp [this]
      rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simpa using hwl), e,
        List.map_cons, List.sum_cons]
      omega
    · have haw : a ≠ w := fun e => hc.1 (e ▸ h)
      by_cases hal : a ∈ l
      · rw [List.filter_cons_of_pos (by simp [hal]), List.filter_cons_of_pos (by simpa using hal),
          List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih hc.2 h]
        omega
      · rw [List.filter_cons_of_neg (by simp [hal, haw]),
          List.filter_cons_of_neg (by simpa using hal), ih hc.2 h]

section sizes
variable {n θ m H V r : ℕ} {A : ℕ → List ℕ} {T : List ℕ} {par sz : ℕ → ℕ}

theorem sizes_spec (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V) (hm : m ≤ n) (R : Rooted n A r T par)
    (hnd : ∀ v < n, (A v).Nodup)
    (hsz : ∀ v ∈ T, sz v = 1 + ((ch A par v).map sz).sum) (hle : ∀ v ∈ T, sz v ≤ n)
    (σ : Regs) (b : Base n θ m H A σ) (M : Mem n H par T σ) (h29 : σ 29 = (T.length : ℤ)) :
    Runs V sizes σ (fun k σ' => k ≤ 15 * T.length + 20 ∧ Tree n H par sz T σ' ∧
      (∀ v < n, σ' (H + 8 * n + v) = if v ∈ T then 1 else σ (H + 8 * n + v)) ∧
      KeepS n H σ σ') := by
  have hTn := len_le R
  have hrT := root_mem R
  have hTpos : 0 < T.length := List.length_pos_of_mem hrT
  unfold sizes
  refine r_seq (r_copy ?_)
  rw [h29]
  refine r_name (fun τ hτ => ?_)
  have t28 : τ 28 = (T.length : ℤ) := by rw [hτ, update_self]
  have tf : ∀ a, a ≠ 28 → τ a = σ a := fun a ha => by rw [hτ, update_of_ne ha]
  clear hτ
  have hdrop : T.drop T.length = [] := List.drop_length
  refine r_seq (r_whileP
    (fun p υ => ∃ i, 1 ≤ i ∧ i ≤ T.length ∧ p = 15 * i ∧ υ 28 = (i : ℤ) ∧
      (∀ j (hj : j < T.length), υ (H + 7 * n + j) = (T[j] : ℤ)) ∧
      (∀ v ∈ T, υ (H + 5 * n + v) = (par v : ℤ)) ∧
      (∀ v ∈ T, υ (H + 6 * n + v) = (acc A par sz (T.drop i) v : ℤ)) ∧
      (∀ v < n, υ (H + 8 * n + v) = if v ∈ T.drop i then 1 else σ (H + 8 * n + v)) ∧
      KeepS n H σ υ)
    (15 * T.length) ?_ ?_ ?_)
  · refine ⟨T.length, hTpos, le_refl _, rfl, t28, fun j hj => ?_, fun v hv => ?_, fun v hv => ?_,
      fun v hv => ?_, fun a ha => tf a (by omega)⟩
    · rw [tf _ (by omega)]; exact M.ord j hj
    · rw [tf _ (by omega)]; exact M.par_ v hv
    · rw [tf _ (by omega), M.one v hv, hdrop]
      simp [acc]
    · rw [tf _ (by omega), hdrop]
      simp
  · rintro p υ ⟨i, hi1, hi, hp, u28, uord, upar, usz, udone, uk⟩ hlt
    have bυ : Base n θ m H A υ := b.frame hH hm (fun a ha => uk a (by omega))
    have u2 := bυ.r2
    have u9 := bυ.r9
    have u10 := bυ.r10
    have u11 := bυ.r11
    have u12 := bυ.r12
    have hi2 : 2 ≤ i := by rw [u2, u28] at hlt; omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < T.length := by omega
    obtain ⟨w, hw⟩ : ∃ w, w = T[j] := ⟨_, rfl⟩
    have hwT : w ∈ T := hw ▸ List.getElem_mem hj
    have hwn := R.lt w hwT
    have hdj : T.drop j = w :: T.drop (j + 1) := by rw [hw]; exact List.drop_eq_getElem_cons hj
    have hwr : w ≠ r := by
      intro h
      have h0 : T[0] = r := by
        have := R.eq
        conv => lhs; arg 1; rw [this]
        rfl
      have : T[j] = T[0] := by rw [← hw, h, h0]
      have := (List.Nodup.getElem_inj_iff R.nodup).mp this
      omega
    -- the parent of `w`
    obtain ⟨q, hqT, hwq⟩ : ∃ q ∈ T, w ∈ ch A par q := by
      have : w ∈ r :: T.flatMap (ch A par) := R.eq ▸ hwT
      rcases List.mem_cons.mp this with h | h
      · exact absurd h hwr
      · exact List.mem_flatMap.mp h
    have hqn := R.lt q hqT
    have hpw : par w = q := R.par_child q hqT w hwq
    have hqw : q ≠ w := by
      intro h
      exact not_self_child R hwT (h ▸ hwq)
    -- all children of `w` have been added
    have hwsz : acc A par sz (T.drop (j + 1)) w = sz w := by
      rw [hsz w hwT, acc]
      congr 3
      refine List.filter_eq_self.mpr (fun c hc => ?_)
      have hcT := child_mem R hwT hc
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hcT
      have : j < i := child_later R hi hj (by rw [e, ← hw]; exact hc)
      have : c ∈ T.drop (j + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨i - (j + 1), by rw [List.length_drop]; omega, ?_⟩
        rw [List.getElem_drop, ← e]
        congr 1
        omega
      simpa using this
    have hwd : w ∉ T.drop (j + 1) := by
      have : (w :: T.drop (j + 1)).Nodup := hdj ▸ R.nodup.sublist (List.drop_sublist _ _)
      exact (List.nodup_cons.mp this).1
    have hchq : (ch A par q).Nodup := (hnd q hqn).filter _
    have hacc : acc A par sz (T.drop j) q = acc A par sz (T.drop (j + 1)) q + sz w := by
      unfold acc
      rw [hdj, sum_filter_cons sz hchq hwq hwd]
      omega
    have hqle : acc A par sz (T.drop j) q ≤ n := by
      refine le_trans ?_ (hle q hqT)
      rw [hsz q hqT, acc]
      have : (((ch A par q).filter fun x => x ∈ T.drop j).map sz).Sublist ((ch A par q).map sz) :=
        List.filter_sublist.map _
      have := this.sum_le_sum (fun _ _ => Nat.zero_le _)
      omega
    have hwle := hle w hwT
    have uw : υ (H + 7 * n + j) = (w : ℤ) := by rw [uord j hj, hw]
    have uwp : υ (H + 5 * n + w) = (q : ℤ) := by rw [upar w hwT, hpw]
    have uwsz : υ (H + 6 * n + w) = (sz w : ℤ) := by rw [usz w hwT, hwsz]
    have uqsz : υ (H + 6 * n + q) = (acc A par sz (T.drop (j + 1)) q : ℤ) := usz q hqT
    unfold sizeBody
    refine r_seq (r_subN (j + 1) 1 u28 u2 (by omega) (by omega) ?_)
    rw [show j + 1 - 1 = j by omega]
    refine r_seq (r_addN (H + 7 * n) j (by simp (disch := omega) only [update_of_ne, u11])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 7 * n + j) (w : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, uw]) ?_)
    refine r_seq (r_addN (H + 8 * n) w (by simp (disch := omega) only [update_of_ne, u12])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_storeN (H + 8 * n + w) 1 (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, u2, Nat.cast_one]) ?_)
    refine r_seq (r_addN (H + 5 * n) w (by simp (disch := omega) only [update_of_ne, u9])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 5 * n + w) (q : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, uwp]) ?_)
    refine r_seq (r_addN (H + 6 * n) w (by simp (disch := omega) only [update_of_ne, u10])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 6 * n + w) (sz w : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, uwsz]) ?_)
    refine r_seq (r_addN (H + 6 * n) q (by simp (disch := omega) only [update_of_ne, u10])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 6 * n + q) (acc A par sz (T.drop (j + 1)) q : ℤ)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, uqsz]) ?_)
    refine r_seq (r_addN (acc A par sz (T.drop (j + 1)) q) (sz w)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_storeN (H + 6 * n + q) ((acc A par sz (T.drop j) q : ℕ) : ℤ)
      (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_self, hacc]) ?_
    refine ⟨15 * j, ⟨j, by omega, by omega, rfl, ?_, fun i hi => ?_, fun v hv => ?_,
      fun v hv => ?_, fun v hv => ?_, fun a ha => ?_⟩, by omega⟩
    · simp (disch := omega) only [update_of_ne, update_self]
    · simp (disch := omega) only [update_of_ne]
      exact uord i hi
    · have := R.lt v hv
      simp (disch := omega) only [update_of_ne]
      exact upar v hv
    · have hvn := R.lt v hv
      rcases eq_or_ne v q with rfl | hne
      · simp (disch := omega) only [update_self]
      · simp (disch := omega) only [update_of_ne]
        rw [usz v hv]
        congr 1
        unfold acc
        congr 3
        refine List.filter_congr (fun c hc => ?_)
        have : c ≠ w := by
          intro e
          exact hne ((R.par_child v hv w (e ▸ hc)).symm.trans hpw)
        rw [hdj]
        simp [this]
    · rcases eq_or_ne v w with rfl | hne
      · simp (disch := omega) only [update_of_ne, update_self]
        rw [if_pos (by rw [hdj]; exact List.mem_cons_self)]
      · simp (disch := omega) only [update_of_ne]
        rw [udone v hv]
        have : v ∈ T.drop j ↔ v ∈ T.drop (j + 1) := by rw [hdj]; simp [hne]
        simp only [this]
    · simp (disch := omega) only [update_of_ne]
      exact uk a ha
  · rintro k p υ ⟨i, hi1, hi, hp, u28, uord, upar, usz, udone, uk⟩ hnlt hk
    have bυ : Base n θ m H A υ := b.frame hH hm (fun a ha => uk a (by omega))
    have u2 := bυ.r2
    have u11 := bυ.r11
    have u12 := bυ.r12
    have hi' : i = 1 := by rw [u2, u28] at hnlt; omega
    subst hi'
    have h0 : T[0] = r := by
      have := R.eq
      conv => lhs; arg 1; rw [this]
      rfl
    have hrn := R.lt r hrT
    have uw : υ (H + 7 * n) = (r : ℤ) := by
      have := uord 0 hTpos
      rwa [add_zero, h0] at this
    have hdrop1 : ∀ v ∈ T, v ≠ r → v ∈ T.drop 1 := by
      intro v hv hne
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hv
      have hi0 : i ≠ 0 := by rintro rfl; exact hne (e.symm.trans h0)
      rw [List.mem_iff_getElem]
      refine ⟨i - 1, by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop, ← e]
      congr 1
      omega
    refine r_seq (r_loadN (H + 7 * n) (r : ℤ) u11 uw ?_)
    refine r_seq (r_addN (H + 8 * n) r (by simp (disch := omega) only [update_of_ne, u12])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_storeN (H + 8 * n + r) 1 (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, u2, Nat.cast_one]) ?_
    refine ⟨by omega, ⟨fun i hi => ?_, fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_,
      fun a ha => ?_⟩
    · simp (disch := omega) only [update_of_ne]
      exact uord i hi
    · have := R.lt v hv
      simp (disch := omega) only [update_of_ne]
      exact upar v hv
    · have := R.lt v hv
      simp (disch := omega) only [update_of_ne]
      rw [usz v hv, hsz v hv]
      unfold acc
      congr 4
      refine List.filter_eq_self.mpr (fun c hc => ?_)
      have hcr : c ≠ r := by
        intro e
        have h1 := R.par_child v hv r (e ▸ hc)
        rw [R.par_root] at h1
        omega
      simpa using hdrop1 c (child_mem R hv hc) hcr
    · rcases eq_or_ne v r with rfl | hne
      · simp (disch := omega) only [update_self]
        rw [if_pos hrT]
      · simp (disch := omega) only [update_of_ne]
        rw [udone v hv]
        have : v ∈ T.drop 1 ↔ v ∈ T := ⟨fun h => List.mem_of_mem_drop h, fun h => hdrop1 v h hne⟩
        simp only [this]
    · simp (disch := omega) only [update_of_ne]
      exact uk a ha

end sizes

/-! ## The output buffer -/

structure Out (n H : ℕ) (l : List (ℕ × ℕ × ℕ)) (σ : Regs) : Prop where
  ptr : σ 14 = ((H + 9 * n + 42 + 3 * l.length : ℕ) : ℤ)
  cnt : σ 15 = (l.length : ℤ)
  cell : ∀ i (hi : i < l.length), σ (H + 9 * n + 42 + 3 * i) = (l[i].1 : ℤ) ∧
    σ (H + 9 * n + 42 + 3 * i + 1) = (l[i].2.1 : ℤ) ∧
    σ (H + 9 * n + 42 + 3 * i + 2) = (l[i].2.2 : ℤ)

theorem Out.frame {n H : ℕ} {l : List (ℕ × ℕ × ℕ)} {σ σ' : Regs} (h : Out n H l σ)
    (h14 : σ' 14 = σ 14) (h15 : σ' 15 = σ 15) (hk : ∀ a, H + 9 * n ≤ a → σ' a = σ a) :
    Out n H l σ' where
  ptr := by rw [h14]; exact h.ptr
  cnt := by rw [h15]; exact h.cnt
  cell i hi := by
    rw [hk _ (by omega), hk _ (by omega), hk _ (by omega)]; exact h.cell i hi

theorem emit_spec {n θ m H V : ℕ} {A : ℕ → List ℕ} (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V)
    (tr x y a c d : ℕ) (l : List (ℕ × ℕ × ℕ)) (σ : Regs) (b : Base n θ m H A σ)
    (O : Out n H l σ) (ht : tr ≤ 31) (hx : x ≤ 31) (hy : y ≤ 31) (ht' : tr ≠ 14) (hx' : x ≠ 14)
    (hy' : y ≠ 14) (ha : σ tr = (a : ℤ)) (hc : σ x = (c : ℤ)) (hd : σ y = (d : ℤ))
    (hl : l.length < n) (Qp : ℕ → Regs → Prop)
    (hQ : ∀ σ' : Regs, Out n H (l ++ [(a, c, d)]) σ' →
      (∀ j, j ≠ 14 → j ≠ 15 → j < H + 9 * n → σ' j = σ j) → Qp 7 σ') :
    Runs V (emit tr x y) σ Qp := by
  have h2 := b.r2
  have h14 := O.ptr
  have h15 := O.cnt
  obtain ⟨p, hp⟩ : ∃ p, p = H + 9 * n + 42 + 3 * l.length := ⟨_, rfl⟩
  rw [← hp] at h14
  unfold emit
  refine r_seq (r_storeN p (a : ℤ) h14 ha ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h14])
    (by simp (disch := omega) only [update_of_ne, h2]) (by omega) ?_)
  refine r_seq (r_storeN (p + 1) (c : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hc]) ?_)
  refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h2]) (by omega) ?_)
  refine r_seq (r_storeN (p + 1 + 1) (d : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hd]) ?_)
  refine r_seq (r_addN (p + 1 + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h2]) (by omega) ?_)
  refine r_addN l.length 1 (by simp (disch := omega) only [update_of_ne, h15])
    (by simp (disch := omega) only [update_of_ne, h2]) (by omega) ?_
  refine hQ _ ⟨?_, ?_, fun i hi => ?_⟩ (fun j j14 j15 hj => ?_)
  · simp (disch := omega) only [update_of_ne, update_self]
    rw [List.length_append, List.length_singleton]
    congr 1
    omega
  · rw [update_self, List.length_append, List.length_singleton]
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [List.getElem_append_left hi']
      simp (disch := omega) only [update_of_ne]
      exact O.cell i hi'
    · rw [← hp]
      refine ⟨?_, ?_, ?_⟩
      · simp (disch := omega) only [update_of_ne, update_self]
        simp
      · simp (disch := omega) only [update_of_ne, update_self]
        simp
      · rw [show p + 2 = p + 1 + 1 from rfl]
        simp (disch := omega) only [update_of_ne, update_self]
        simp
  · simp (disch := omega) only [update_of_ne]

end MinDegST.Theta

namespace MinDegST.Theta
open MinDegST.RAM Function

/-! ## One tree -/

theorem parent_mem {n r : ℕ} {A : ℕ → List ℕ} {T : List ℕ} {par : ℕ → ℕ}
    (R : Rooted n A r T par) {v : ℕ} (hv : v ∈ T) (hne : v ≠ r) :
    par v ∈ T ∧ v ∈ ch A par (par v) := by
  have : v ∈ r :: T.flatMap (ch A par) := R.eq ▸ hv
  rcases List.mem_cons.mp this with h | h
  · exact absurd h hne
  · obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp h
    rw [R.par_child q hq v hc]
    exact ⟨hq, hc⟩

theorem mem_drop_one {n r : ℕ} {A : ℕ → List ℕ} {T : List ℕ} {par : ℕ → ℕ}
    (R : Rooted n A r T par) {v : ℕ} (hv : v ∈ T.drop 1) : v ∈ T ∧ v ≠ r := by
  refine ⟨List.mem_of_mem_drop hv, ?_⟩
  have e : T = r :: T.drop 1 := by
    conv_lhs => rw [R.eq]
    conv_rhs => arg 2; rw [R.eq]
    rfl
  have h : (r :: T.drop 1).Nodup := e ▸ R.nodup
  intro hvr
  exact (List.nodup_cons.mp h).1 (hvr ▸ hv)

section tree
variable {n θ m H V : ℕ} {A : ℕ → List ℕ} {T : ℕ → List ℕ} {P S : ℕ → ℕ → ℕ}

theorem cent_mem (I : Inst n A T P S) {s : ℕ} (hs : s < n) : cent T S s ∈ T s := by
  have hsT := root_mem (I.rooted s hs)
  unfold cent
  cases h : (T s).filter fun v => (T s).length ≤ 2 * S s v with
  | nil => exact hsT
  | cons a l =>
    have : (a :: l).getLastD s ∈ a :: l := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      exact List.getLast_mem _
    rw [← h] at this ⊢
    exact (List.mem_filter.mp this).1

theorem len_comp (I : Inst n A T P S) {r s : ℕ} (hr : r < n) (hs : s ∈ T r) :
    (T s).length = (T r).length := by
  have hsn := (I.rooted r hr).lt s hs
  have h : (T s).toFinset = (T r).toFinset := by
    ext v
    rw [List.mem_toFinset, List.mem_toFinset]
    exact I.comp r hr s hs v
  have := congrArg Finset.card h
  rwa [List.toFinset_card_of_nodup (I.rooted s hsn).nodup,
    List.toFinset_card_of_nodup (I.rooted r hr).nodup] at this

theorem compOut_length (I : Inst n A T P S) {s : ℕ} (hs : s < n) :
    (compOut T P S θ s).length ≤ (T s).length := by
  have hpos : 0 < (T s).length := List.length_pos_of_mem (root_mem (I.rooted s hs))
  unfold compOut
  split_ifs with h
  · simp only [List.length_singleton]; omega
  · refine le_trans (List.length_filterMap_le _ _) ?_
    rw [List.length_drop, len_comp I hs (cent_mem I hs)]
    omega

/-- Registers and cells that processing one tree never changes. -/
def KeepH (n H : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a ≤ 13 ∨ a = 16 ∨ a = 17 ∨ a = 18 ∨ (H ≤ a ∧ a < H + 5 * n)) → σ' a = σ a

theorem cent_spec (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V) (hm : m ≤ n) (I : Inst n A T P S)
    (s : ℕ) (hs : s < n) (σ : Regs) (b : Base n θ m H A σ)
    (Tr : Tree n H (P s) (S s) (T s) σ) (h29 : σ 29 = ((T s).length : ℤ))
    (h20 : σ 20 = (s : ℤ)) (h28 : σ 28 = 0) :
    Runs V (.whilelt 28 29 centBody) σ (fun k σ' => k ≤ 10 * (T s).length + 1 ∧
      σ' 20 = (cent T S s : ℤ) ∧ σ' 29 = ((T s).length : ℤ) ∧
      (∀ a, a ≠ 20 → a ≠ 22 → a ≠ 24 → a ≠ 25 → a ≠ 28 → σ' a = σ a)) := by
  have R := I.rooted s hs
  have hTn := len_le R
  refine r_count (c := 8) (N := (T s).length)
    (fun i τ => τ 20 = ((((T s).take i).filter fun v => (T s).length ≤ 2 * S s v).getLastD s : ℕ)
      ∧ (∀ a, a ≠ 20 → a ≠ 22 → a ≠ 24 → a ≠ 25 → a ≠ 28 → τ a = σ a))
    ⟨by simpa using h20, fun _ _ _ _ _ _ => rfl⟩ h28 h29 ?_ ?_
  · rintro i hi τ ⟨t20, tf⟩ t28 t29
    have bτ : Base n θ m H A τ := b.frame hH hm
      (fun a ha => tf a (by omega) (by omega) (by omega) (by omega) (by omega))
    have t2 := bτ.r2
    have t10 := bτ.r10
    have t11 := bτ.r11
    obtain ⟨v, hv⟩ : ∃ v, v = (T s)[i] := ⟨_, rfl⟩
    have hvT : v ∈ T s := hv ▸ List.getElem_mem hi
    have hvn := R.lt v hvT
    have hvs := I.size_le s hs v hvT
    have tord : τ (H + 7 * n + i) = (v : ℤ) := by
      rw [tf _ (by omega) (by omega) (by omega) (by omega) (by omega), Tr.ord i hi, hv]
    have tsz : τ (H + 6 * n + v) = (S s v : ℤ) := by
      rw [tf _ (by omega) (by omega) (by omega) (by omega) (by omega), Tr.sz_ v hvT]
    have hstep : (((T s).take (i + 1)).filter fun v => (T s).length ≤ 2 * S s v).getLastD s =
        if (T s).length ≤ 2 * S s v then v
        else (((T s).take i).filter fun v => (T s).length ≤ 2 * S s v).getLastD s := by
      rw [List.take_succ_eq_append_getElem hi, List.filter_append, ← hv]
      split_ifs with h
      · rw [List.filter_cons_of_pos (by simpa using h), List.filter_nil, List.getLastD_concat]
      · rw [List.filter_cons_of_neg (by simpa using h), List.filter_nil, List.append_nil]
    unfold centBody
    refine r_seq (r_addN (H + 7 * n) i t11 t28 (by omega) ?_)
    refine r_seq (r_loadN (H + 7 * n + i) (v : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, tord]) ?_)
    refine r_seq (r_addN (H + 6 * n) v (by simp (disch := omega) only [update_of_ne, t10])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 6 * n + v) (S s v : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, tsz]) ?_)
    refine r_seq (r_addN (S s v) (S s v) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_name (fun υ hυ => ?_)
    have u22 : υ 22 = (v : ℤ) := by rw [hυ]; simp (disch := omega) only [update_of_ne, update_self]
    have u25 : υ 25 = ((S s v + S s v : ℕ) : ℤ) := by rw [hυ, update_self]
    have uf : ∀ a, a ≠ 22 → a ≠ 24 → a ≠ 25 → υ a = τ a := by
      intro a a1 a2 a3
      rw [hυ]; simp (disch := omega) only [update_of_ne]
    clear hυ
    have u29 : υ 29 = ((T s).length : ℤ) := by rw [uf 29 (by omega) (by omega) (by omega), t29]
    have u28 : υ 28 = (i : ℤ) := by rw [uf 28 (by omega) (by omega) (by omega), t28]
    have u2 : υ 2 = ((1 : ℕ) : ℤ) := by rw [uf 2 (by omega) (by omega) (by omega), t2]
    have u20 : υ 20 = τ 20 := uf 20 (by omega) (by omega) (by omega)
    -- the final increment
    have fin : ∀ (k : ℕ) (χ : Regs), k ≤ 2 →
        χ 20 = ((((T s).take (i + 1)).filter fun v => (T s).length ≤ 2 * S s v).getLastD s : ℕ) →
        (∀ a, a ≠ 20 → χ a = υ a) →
        Runs V (.add 28 28 2) χ (fun k2 σ' => 1 + (1 + (1 + (1 + (1 + (k + k2))))) ≤ 8 ∧
          (σ' 20 = ((((T s).take (i + 1)).filter fun v => (T s).length ≤ 2 * S s v).getLastD s : ℕ)
            ∧ (∀ a, a ≠ 20 → a ≠ 22 → a ≠ 24 → a ≠ 25 → a ≠ 28 → σ' a = σ a)) ∧
          σ' 28 = ((i + 1 : ℕ) : ℤ) ∧ σ' 29 = ((T s).length : ℤ)) := by
      intro k χ hk c20 cf
      refine r_addN i 1 (by rw [cf 28 (by omega), u28]) (by rw [cf 2 (by omega), u2]) (by omega) ?_
      refine ⟨by omega, ⟨by rw [update_of_ne (by omega), c20], fun a a1 a2 a3 a4 a5 => ?_⟩,
        update_self .., by rw [update_of_ne (by omega), cf 29 (by omega), u29]⟩
      rw [update_of_ne a5, cf a a1, uf a a2 a3 a4]
      exact tf a a1 a2 a3 a4 a5
    refine r_seq (r_ifle ?_ ?_)
    · intro h
      rw [u29, u25] at h
      have h' : (T s).length ≤ 2 * S s v := by omega
      rw [if_pos h'] at hstep
      refine r_copy ?_
      refine fin 2 _ (by omega) ?_ (fun a ha => update_of_ne ha _ _)
      rw [update_self, u22, hstep]
    · intro h
      rw [u29, u25] at h
      have h' : ¬ (T s).length ≤ 2 * S s v := by omega
      rw [if_neg h'] at hstep
      refine r_skip ?_
      refine fin 2 _ (by omega) ?_ (fun _ _ => rfl)
      rw [u20, t20, hstep]
  · rintro k τ hk ⟨t20, tf⟩ t28 t29
    rw [List.take_length] at t20
    exact ⟨by omega, t20, t29, tf⟩

theorem cut_spec (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V) (hm : m ≤ n) (hθ : θ ≤ n)
    (I : Inst n A T P S) (c : ℕ) (hc : c < n) (l : List (ℕ × ℕ × ℕ))
    (hl : l.length + (T c).length ≤ n) (σ : Regs) (b : Base n θ m H A σ)
    (Tr : Tree n H (P c) (S c) (T c) σ) (O : Out n H l σ) (h29 : σ 29 = ((T c).length : ℤ))
    (h28 : σ 28 = ((1 : ℕ) : ℤ)) :
    Runs V (.whilelt 28 29 cutBody) σ (fun k σ' => k ≤ 21 * (T c).length + 1 ∧
      Out n H (l ++ ((T c).drop 1).filterMap (cut P S θ c)) σ' ∧
      (∀ a, a ≠ 14 → a ≠ 15 → a ≠ 22 → a ≠ 23 → a ≠ 24 → a ≠ 25 → a ≠ 26 → a ≠ 28 →
        a < H + 9 * n → σ' a = σ a)) := by
  have R := I.rooted c hc
  have hTn := len_le R
  have hTpos : 0 < (T c).length := List.length_pos_of_mem (root_mem R)
  refine r_whileP
    (fun p τ => ∃ i, 1 ≤ i ∧ i ≤ (T c).length ∧ p = 21 * ((T c).length - i) ∧ τ 28 = (i : ℤ) ∧
      Out n H (l ++ (((T c).take i).drop 1).filterMap (cut P S θ c)) τ ∧
      (∀ a, a ≠ 14 → a ≠ 15 → a ≠ 22 → a ≠ 23 → a ≠ 24 → a ≠ 25 → a ≠ 26 → a ≠ 28 →
        a < H + 9 * n → τ a = σ a))
    (21 * ((T c).length - 1)) ?_ ?_ ?_
  · have e : (((T c).take 1).drop 1).filterMap (cut P S θ c) = [] := by
      rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
      rfl
    refine ⟨1, le_refl _, hTpos, rfl, h28, ?_, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
    rw [e, List.append_nil]
    exact O
  · rintro p τ ⟨i, hi1, hi, hp, t28, tO, tf⟩ hlt
    have bτ : Base n θ m H A τ := b.frame hH hm
      (fun a ha => tf a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
    have t2 := bτ.r2
    have t4 := bτ.r4
    have t9 := bτ.r9
    have t10 := bτ.r10
    have t11 := bτ.r11
    have t29 : τ 29 = ((T c).length : ℤ) := by
      rw [tf 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), h29]
    have hiT : i < (T c).length := by rw [t28, t29] at hlt; omega
    obtain ⟨v, hv⟩ : ∃ v, v = (T c)[i] := ⟨_, rfl⟩
    have hvd : v ∈ (T c).drop 1 := by
      rw [List.mem_iff_getElem]
      refine ⟨i - 1, by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop, hv]
      congr 1
      omega
    obtain ⟨hvT, hvc⟩ := mem_drop_one R hvd
    have hvn := R.lt v hvT
    obtain ⟨hqT, _⟩ := parent_mem R hvT hvc
    obtain ⟨q, hq⟩ : ∃ q, q = P c v := ⟨_, rfl⟩
    rw [← hq] at hqT
    have hqn := R.lt q hqT
    have hvs := I.size_le c hc v hvT
    have hqs := I.size_le c hc q hqT
    have hkeepT : ∀ a, H + 5 * n ≤ a → a < H + 8 * n → τ a = σ a := fun a h1 h2 =>
      tf a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    have tT : Tree n H (P c) (S c) (T c) τ := Tr.frame hTn R.lt hkeepT
    have tord : τ (H + 7 * n + i) = (v : ℤ) := by rw [tT.ord i hiT, hv]
    have tpar : τ (H + 5 * n + v) = (q : ℤ) := by rw [tT.par_ v hvT, hq]
    have tszv : τ (H + 6 * n + v) = (S c v : ℤ) := tT.sz_ v hvT
    have tszq : τ (H + 6 * n + q) = (S c q : ℤ) := tT.sz_ q hqT
    have hstep : (((T c).take (i + 1)).drop 1).filterMap (cut P S θ c) =
        (((T c).take i).drop 1).filterMap (cut P S θ c) ++ (cut P S θ c v).toList := by
      rw [List.take_succ_eq_append_getElem hiT, ← hv,
        List.drop_append_of_le_length (by rw [List.length_take]; omega), List.filterMap_append]
      congr 1
    have hlen : (l ++ (((T c).take i).drop 1).filterMap (cut P S θ c)).length < n := by
      rw [List.length_append]
      have := List.length_filterMap_le (cut P S θ c) (((T c).take i).drop 1)
      rw [List.length_drop, List.length_take] at this
      omega
    unfold cutBody
    refine r_seq (r_addN (H + 7 * n) i t11 t28 (by omega) ?_)
    refine r_seq (r_loadN (H + 7 * n + i) (v : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, tord]) ?_)
    refine r_seq (r_addN (H + 5 * n) v (by simp (disch := omega) only [update_of_ne, t9])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 5 * n + v) (q : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, tpar]) ?_)
    refine r_seq (r_addN (H + 6 * n) v (by simp (disch := omega) only [update_of_ne, t10])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 6 * n + v) (S c v : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, tszv]) ?_)
    refine r_seq (r_addN (H + 6 * n) q (by simp (disch := omega) only [update_of_ne, t10])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 6 * n + q) (S c q : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, tszq]) ?_)
    refine r_name (fun υ hυ => ?_)
    have u22 : υ 22 = (v : ℤ) := by rw [hυ]; simp (disch := omega) only [update_of_ne, update_self]
    have u23 : υ 23 = (q : ℤ) := by rw [hυ]; simp (disch := omega) only [update_of_ne, update_self]
    have u25 : υ 25 = (S c v : ℤ) := by
      rw [hυ]; simp (disch := omega) only [update_of_ne, update_self]
    have u26 : υ 26 = (S c q : ℤ) := by rw [hυ, update_self]
    have uf : ∀ a, a ≠ 22 → a ≠ 23 → a ≠ 24 → a ≠ 25 → a ≠ 26 → υ a = τ a := by
      intro a a1 a2 a3 a4 a5
      rw [hυ]; simp (disch := omega) only [update_of_ne]
    clear hυ
    have ufr : ∀ a, (a ≤ 21 ∨ 27 ≤ a) → υ a = τ a := fun a ha =>
      uf a (by omega) (by omega) (by omega) (by omega) (by omega)
    have bυ : Base n θ m H A υ := bτ.frame hH hm (fun a ha => ufr a (by omega))
    have u4 := bυ.r4
    have u16 := bυ.r16
    have uO : Out n H (l ++ (((T c).take i).drop 1).filterMap (cut P S θ c)) υ :=
      tO.frame (ufr 14 (by omega)) (ufr 15 (by omega)) (fun a ha => ufr a (by omega))
    have fin : ∀ (k : ℕ) (χ : Regs), k ≤ 10 →
        Out n H (l ++ (((T c).take (i + 1)).drop 1).filterMap (cut P S θ c)) χ →
        (∀ a, a ≠ 14 → a ≠ 15 → a < H + 9 * n → χ a = υ a) →
        Runs V (.add 28 28 2) χ (fun k2 σ' => ∃ p', (∃ i, 1 ≤ i ∧ i ≤ (T c).length ∧
          p' = 21 * ((T c).length - i) ∧ σ' 28 = (i : ℤ) ∧
          Out n H (l ++ (((T c).take i).drop 1).filterMap (cut P S θ c)) σ' ∧
          (∀ a, a ≠ 14 → a ≠ 15 → a ≠ 22 → a ≠ 23 → a ≠ 24 → a ≠ 25 → a ≠ 26 → a ≠ 28 →
            a < H + 9 * n → σ' a = σ a)) ∧
          1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (k + k2)))))))) + 2 + p' ≤ p) := by
      intro k χ hk cO cf
      have c28 : χ 28 = (i : ℤ) := by
        rw [cf 28 (by omega) (by omega) (by omega), ufr 28 (by omega), t28]
      have c2 : χ 2 = ((1 : ℕ) : ℤ) := by
        rw [cf 2 (by omega) (by omega) (by omega), bυ.r2]
      refine r_addN i 1 c28 c2 (by omega) ?_
      refine ⟨_, ⟨i + 1, by omega, by omega, rfl, update_self .., ?_, ?_⟩, by omega⟩
      · exact cO.frame (update_of_ne (by omega) _ _) (update_of_ne (by omega) _ _)
          (fun a ha => update_of_ne (by omega) _ _)
      · intro a a1 a2 a3 a4 a5 a6 a7 a8 a9
        rw [update_of_ne a8, cf a a1 a2 a9, uf a a3 a4 a5 a6 a7]
        exact tf a a1 a2 a3 a4 a5 a6 a7 a8 a9
    have skipcase : cut P S θ c v = none → ∀ (k : ℕ), k ≤ 10 →
        Runs V (.add 28 28 2) υ (fun k2 σ' => ∃ p', (∃ i, 1 ≤ i ∧ i ≤ (T c).length ∧
          p' = 21 * ((T c).length - i) ∧ σ' 28 = (i : ℤ) ∧
          Out n H (l ++ (((T c).take i).drop 1).filterMap (cut P S θ c)) σ' ∧
          (∀ a, a ≠ 14 → a ≠ 15 → a ≠ 22 → a ≠ 23 → a ≠ 24 → a ≠ 25 → a ≠ 26 → a ≠ 28 →
            a < H + 9 * n → σ' a = σ a)) ∧
          1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (k + k2)))))))) + 2 + p' ≤ p) := by
      intro hn k hk
      rw [hn, Option.toList_none, List.append_nil] at hstep
      exact fin k υ hk (hstep.symm ▸ uO) (fun _ _ _ _ => rfl)
    refine r_seq (r_ifle ?_ ?_)
    · intro h1
      rw [u25, u4] at h1
      refine r_ifle ?_ ?_
      · intro h2
        rw [u26, u4] at h2
        refine r_skip (skipcase ?_ 2 (by omega))
        unfold cut
        rw [if_neg (by rw [← hq]; omega)]
      · intro h2
        rw [u26, u4] at h2
        have hcv : cut P S θ c v = some (0, v, q) := by
          unfold cut
          rw [if_pos (by rw [← hq]; omega), hq]
        refine emit_spec hH hV 16 22 23 0 v q _ υ bυ uO (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by rw [u16]; rfl) u22 u23 hlen _ (fun χ cO cf => ?_)
        refine fin _ χ (by omega) ?_ cf
        rw [hstep, hcv, Option.toList_some, ← List.append_assoc]
        exact cO
    · intro h1
      rw [u25, u4] at h1
      refine r_skip (skipcase ?_ 2 (by omega))
      unfold cut
      rw [if_neg (by omega)]
  · rintro k p τ ⟨i, hi1, hi, hp, t28, tO, tf⟩ hnlt hk
    have t29 : τ 29 = ((T c).length : ℤ) := by
      rw [tf 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), h29]
    have hiT : i = (T c).length := by rw [t28, t29] at hnlt; omega
    rw [hiT, List.take_length] at tO
    exact ⟨by omega, tO, tf⟩

theorem handle_spec (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V) (hm : m ≤ n) (hθ : θ ≤ n)
    (I : Inst n A T P S) (s : ℕ) (hs : s < n) (l : List (ℕ × ℕ × ℕ))
    (hl : l.length + (T s).length ≤ n) (σ : Regs) (b : Base n θ m H A σ)
    (O : Out n H l σ) (h18 : σ 18 = (s : ℤ)) :
    Runs V handle σ (fun k σ' => k ≤ 230 * (T s).length ∧
      Out n H (l ++ compOut T P S θ s) σ' ∧
      (∀ v < n, σ' (H + 8 * n + v) = if v ∈ T s then 1 else σ (H + 8 * n + v)) ∧
      KeepH n H σ σ') := by
  have R := I.rooted s hs
  have hTn := len_le R
  have hsT := root_mem R
  have hTpos : 0 < (T s).length := List.length_pos_of_mem hsT
  unfold handle
  refine r_seq (r_copy ?_)
  rw [h18]
  refine r_name (fun τ hτ => ?_)
  have t20 : τ 20 = (s : ℤ) := by rw [hτ, update_self]
  have tf : ∀ a, a ≠ 20 → τ a = σ a := fun a ha => by rw [hτ, update_of_ne ha]
  clear hτ
  have bτ : Base n θ m H A τ := b.frame hH hm (fun a ha => tf a (by omega))
  refine r_seq (r_mono (bfs_spec hH hV hm R I.anodup hs τ bτ t20) ?_)
  rintro k1 υ ⟨hk1, uM, u29, uk⟩
  have bυ : Base n θ m H A υ := bτ.frame hH hm (fun a ha => uk a (by omega))
  refine r_seq (r_mono (sizes_spec hH hV hm R I.anodup (I.size s hs) (I.size_le s hs) υ bυ uM u29) ?_)
  rintro k2 χ ⟨hk2, cT, cdone, ck⟩
  have bχ : Base n θ m H A χ := bυ.frame hH hm (fun a ha => ck a (by omega))
  have c29 : χ 29 = ((T s).length : ℤ) := by rw [ck 29 (by omega), u29]
  have c17 := bχ.r17
  have c14 : ∀ a, (a ≤ 18 ∨ H + 9 * n ≤ a) → χ a = σ a := by
    intro a ha
    rw [ck a (by omega), uk a (by omega), tf a (by omega)]
  have cO : Out n H l χ := O.frame (c14 14 (by omega)) (c14 15 (by omega))
    (fun a ha => c14 a (by omega))
  have cdone' : ∀ v < n, χ (H + 8 * n + v) = if v ∈ T s then 1 else σ (H + 8 * n + v) := by
    intro v hv
    rw [cdone v hv, uk _ (by omega), tf _ (by omega)]
  have ckeep : KeepH n H σ χ := by
    intro a ha
    rw [ck a (by omega), uk a (by omega), tf a (by omega)]
  refine r_ifle ?_ ?_
  · intro h
    rw [c29, c17] at h
    have hsmall : (T s).length ≤ 2 * θ := by omega
    obtain ⟨x, hx⟩ : ∃ x, x = (T s)[(T s).length - 1] := ⟨_, rfl⟩
    have hxD : (T s).getLastD s = x := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), hx]
      rfl
    have hxn : x < n := R.lt x (hx ▸ List.getElem_mem _)
    have hco : compOut T P S θ s = [(1, x, x)] := by
      unfold compOut
      rw [if_pos hsmall, hxD]
    have c2 := bχ.r2
    have c11 := bχ.r11
    have cx : χ (H + 7 * n + ((T s).length - 1)) = (x : ℤ) := by rw [cT.ord _ (by omega), hx]
    unfold special
    refine r_seq (r_subN (T s).length 1 c29 c2 (by omega) (by omega) ?_)
    refine r_seq (r_addN (H + 7 * n) ((T s).length - 1)
      (by simp (disch := omega) only [update_of_ne, c11])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 7 * n + ((T s).length - 1)) (x : ℤ)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, cx]) ?_)
    refine r_name (fun ψ hψ => ?_)
    have p22 : ψ 22 = (x : ℤ) := by rw [hψ, update_self]
    have pf : ∀ a, a ≠ 22 → a ≠ 24 → ψ a = χ a := by
      intro a a1 a2
      rw [hψ]; simp (disch := omega) only [update_of_ne]
    clear hψ
    have bψ : Base n θ m H A ψ := bχ.frame hH hm (fun a ha => pf a (by omega) (by omega))
    have pO : Out n H l ψ := cO.frame (pf 14 (by omega) (by omega)) (pf 15 (by omega) (by omega))
      (fun a ha => pf a (by omega) (by omega))
    refine emit_spec hH hV 2 22 22 1 x x l ψ bψ pO (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) bψ.r2 p22 p22 (by omega) _ (fun ω oO of => ?_)
    refine ⟨by omega, hco ▸ oO, fun v hv => ?_, fun a ha => ?_⟩
    · rw [of _ (by omega) (by omega) (by omega), pf _ (by omega) (by omega)]
      exact cdone' v hv
    · rw [of a (by omega) (by omega) (by omega), pf a (by omega) (by omega)]
      exact ckeep a ha
  · intro h
    rw [c29, c17] at h
    have hlarge : ¬ (T s).length ≤ 2 * θ := by omega
    obtain ⟨c, hc⟩ : ∃ c, c = cent T S s := ⟨_, rfl⟩
    have hcT : c ∈ T s := hc ▸ cent_mem I hs
    have hcn := R.lt c hcT
    have Rc := I.rooted c hcn
    have hlen : (T c).length = (T s).length := len_comp I hs hcT
    have hco : compOut T P S θ s = ((T c).drop 1).filterMap (cut P S θ c) := by
      unfold compOut
      rw [if_neg hlarge, ← hc]
    unfold large
    refine r_seq (r_constN 0 (by omega) ?_)
    refine r_name (fun ψ hψ => ?_)
    have p28 : ψ 28 = 0 := by rw [hψ, update_self]; rfl
    have pf : ∀ a, a ≠ 28 → ψ a = χ a := fun a ha => by rw [hψ, update_of_ne ha]
    clear hψ
    have bψ : Base n θ m H A ψ := bχ.frame hH hm (fun a ha => pf a (by omega))
    have pT : Tree n H (P s) (S s) (T s) ψ := cT.frame hTn R.lt (fun a h1 h2 => pf a (by omega))
    have p20 : ψ 20 = (s : ℤ) := by
      rw [pf 20 (by omega), ck 20 (by omega), uk 20 (by omega), t20]
    have p29 : ψ 29 = ((T s).length : ℤ) := by rw [pf 29 (by omega), c29]
    refine r_seq (r_mono (cent_spec hH hV hm I s hs ψ bψ pT p29 p20 p28) ?_)
    rintro k3 ω ⟨hk3, o20, o29, of⟩
    rw [← hc] at o20
    have of' : ∀ a, (a ≤ 19 ∨ 29 ≤ a) → ω a = ψ a := fun a ha =>
      of a (by omega) (by omega) (by omega) (by omega) (by omega)
    have bω : Base n θ m H A ω := bψ.frame hH hm (fun a ha => of' a (by omega))
    refine r_seq (r_mono (bfs_spec hH hV hm Rc I.anodup hcn ω bω o20) ?_)
    rintro k4 α ⟨hk4, aM, a29, ak⟩
    have bα : Base n θ m H A α := bω.frame hH hm (fun a ha => ak a (by omega))
    refine r_seq (r_mono (sizes_spec hH hV hm Rc I.anodup (I.size c hcn) (I.size_le c hcn)
      α bα aM a29) ?_)
    rintro k5 β ⟨hk5, βT, βdone, βk⟩
    have bβ : Base n θ m H A β := bα.frame hH hm (fun a ha => βk a (by omega))
    refine r_seq (r_constN 1 (by omega) ?_)
    refine r_name (fun γ hγ => ?_)
    have g28 : γ 28 = ((1 : ℕ) : ℤ) := by rw [hγ, update_self]
    have gf : ∀ a, a ≠ 28 → γ a = β a := fun a ha => by rw [hγ, update_of_ne ha]
    clear hγ
    have gall : ∀ a, (a ≤ 18 ∨ H + 9 * n ≤ a) → γ a = χ a := by
      intro a ha
      rw [gf a (by omega), βk a (by omega), ak a (by omega), of' a (by omega), pf a (by omega)]
    have bγ : Base n θ m H A γ := bβ.frame hH hm (fun a ha => gf a (by omega))
    have gT : Tree n H (P c) (S c) (T c) γ :=
      βT.frame (len_le Rc) Rc.lt (fun a h1 h2 => gf a (by omega))
    have gO : Out n H l γ := cO.frame (gall 14 (by omega)) (gall 15 (by omega))
      (fun a ha => gall a (by omega))
    have g29 : γ 29 = ((T c).length : ℤ) := by rw [gf 29 (by omega), βk 29 (by omega), a29]
    refine r_mono (cut_spec hH hV hm hθ I c hcn l (by omega) γ bγ gT gO g29 g28) ?_
    rintro k6 δ ⟨hk6, δO, δf⟩
    refine ⟨by omega, hco ▸ δO, fun v hv => ?_, fun a ha => ?_⟩
    · have e1 : δ (H + 8 * n + v) = β (H + 8 * n + v) := by
        rw [δf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega), gf _ (by omega)]
      have e2 : α (H + 8 * n + v) = χ (H + 8 * n + v) := by
        rw [ak _ (by omega), of' _ (by omega), pf _ (by omega)]
      have e3 : v ∈ T c ↔ v ∈ T s := I.comp s hs c hcT v
      rw [e1, βdone v hv, e2, cdone' v hv]
      simp only [e3]
      split_ifs <;> rfl
    · rw [δf a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega), gf a (by omega), βk a (by omega), ak a (by omega), of' a (by omega),
        pf a (by omega)]
      exact ckeep a ha

end tree
end MinDegST.Theta

namespace MinDegST.Theta
open MinDegST.RAM Function

/-! ## Building the adjacency lists -/

theorem link_spec {n H V : ℕ} (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V) (x y a b e : ℕ)
    (A : ℕ → List ℕ) (σ : Regs) (hx : x = 22 ∨ x = 23) (hy : y = 22 ∨ y = 23)
    (ha : σ x = (a : ℤ)) (hb : σ y = (b : ℤ)) (han : a < n) (hbn : b < n) (he : e < 2 * n)
    (h2 : σ 2 = ((1 : ℕ) : ℤ)) (h6 : σ 6 = (H : ℤ)) (h7 : σ 7 = ((H + n : ℕ) : ℤ))
    (h8 : σ 8 = ((H + 3 * n : ℕ) : ℤ)) (h18 : σ 18 = (e : ℤ))
    (hll : ∀ u < n, LL σ (H + n) (H + 3 * n) e (σ (H + u)) (A u)) (Qp : ℕ → Regs → Prop)
    (hQ : ∀ σ' : Regs, σ' 18 = ((e + 1 : ℕ) : ℤ) →
      (∀ u < n, LL σ' (H + n) (H + 3 * n) (e + 1) (σ' (H + u)) (push A a b u)) →
      (∀ j, j ≠ 18 → j ≠ 24 → j ≠ 25 → j ≠ 26 → j ≠ 27 → (j < H ∨ H + 5 * n ≤ j) → σ' j = σ j) →
      Qp 9 σ') :
    Runs V (link x y) σ Qp := by
  have x1 : x ≠ 24 ∧ x ≠ 25 ∧ x ≠ 26 ∧ x ≠ 27 ∧ x ≤ 23 := by omega
  have y1 : y ≠ 24 ∧ y ≠ 25 ∧ y ≠ 26 ∧ y ≠ 27 ∧ y ≤ 23 := by omega
  obtain ⟨x24, x25, x26, x27, x23⟩ := x1
  obtain ⟨y24, y25, y26, y27, y23⟩ := y1
  obtain ⟨hd, hhd⟩ : ∃ hd : ℤ, hd = σ (H + a) := ⟨_, rfl⟩
  unfold link
  refine r_seq (r_addN (H + 3 * n) e h8 h18 (by omega) ?_)
  refine r_seq (r_storeN (H + 3 * n + e) (b : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hb]) ?_)
  refine r_seq (r_addN H a (by simp (disch := omega) only [update_of_ne, h6])
    (by simp (disch := omega) only [update_of_ne, ha]) (by omega) ?_)
  refine r_seq (r_loadN (H + a) hd (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hhd]) ?_)
  refine r_seq (r_addN (H + n) e (by simp (disch := omega) only [update_of_ne, h7])
    (by simp (disch := omega) only [update_of_ne, h18]) (by omega) ?_)
  refine r_seq (r_storeN (H + n + e) hd (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
  refine r_seq (r_addN e 1 (by simp (disch := omega) only [update_of_ne, h18])
    (by simp (disch := omega) only [update_of_ne, h2]) (by omega) ?_)
  refine r_seq (r_storeN (H + a) ((e + 1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_addN e 1 (by simp (disch := omega) only [update_of_ne, h18])
    (by simp (disch := omega) only [update_of_ne, h2]) (by omega) ?_
  refine hQ _ (update_self ..) (fun u hu => ?_) (fun j j18 j24 j25 j26 j27 hj => ?_)
  swap
  · simp (disch := omega) only [update_of_ne]
  have hframe : ∀ (τ : Regs), (∀ e' < e, τ (H + n + e') = σ (H + n + e')) →
      (∀ e' < e, τ (H + 3 * n + e') = σ (H + 3 * n + e')) → ∀ (l : List ℕ) (h : ℤ),
      LL σ (H + n) (H + 3 * n) e h l → LL τ (H + n) (H + 3 * n) (e + 1) h l :=
    fun τ h1 h2 => LL_frame (by omega) h1 h2
  unfold push
  rcases eq_or_ne u a with rfl | hne
  · rw [update_self]
    refine ⟨e, by omega, ?_, ?_, ?_⟩
    · simp (disch := omega) only [update_of_ne, update_self]
    · simp (disch := omega) only [update_of_ne, update_self]
    · have en : ∀ τ : Regs, τ (H + n + e) = hd → (∀ e' < e, τ (H + n + e') = σ (H + n + e')) →
          (∀ e' < e, τ (H + 3 * n + e') = σ (H + 3 * n + e')) →
          LL τ (H + n) (H + 3 * n) (e + 1) (τ (H + n + e)) (A u) := by
        intro τ h1 h2 h3
        rw [h1, hhd]
        exact hframe τ h2 h3 _ _ (hll u hu)
      refine en _ ?_ (fun e' he' => ?_) (fun e' he' => ?_)
      · simp (disch := omega) only [update_of_ne, update_self]
      · simp (disch := omega) only [update_of_ne]
      · simp (disch := omega) only [update_of_ne]
  · rw [update_of_ne hne]
    have en : ∀ τ : Regs, τ (H + u) = σ (H + u) → (∀ e' < e, τ (H + n + e') = σ (H + n + e')) →
        (∀ e' < e, τ (H + 3 * n + e') = σ (H + 3 * n + e')) →
        LL τ (H + n) (H + 3 * n) (e + 1) (τ (H + u)) (A u) := by
      intro τ h1 h2 h3
      rw [h1]
      exact hframe τ h2 h3 _ _ (hll u hu)
    refine en _ ?_ (fun e' he' => ?_) (fun e' he' => ?_)
    · simp (disch := omega) only [update_of_ne]
    · simp (disch := omega) only [update_of_ne]
    · simp (disch := omega) only [update_of_ne]

theorem adjOf_snoc (l : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    adjOf (l ++ [e]) = push (push (adjOf l) e.1 e.2) e.2 e.1 := by
  unfold adjOf
  rw [List.foldl_append]
  rfl

theorem build_spec {n H V B : ℕ} (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V)
    (es : List (ℕ × ℕ)) (hm : es.length ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hB : B + 5 + 2 * es.length ≤ H)
    (σ : Regs) (h2 : σ 2 = ((1 : ℕ) : ℤ)) (h6 : σ 6 = (H : ℤ)) (h7 : σ 7 = ((H + n : ℕ) : ℤ))
    (h8 : σ 8 = ((H + 3 * n : ℕ) : ℤ)) (h18 : σ 18 = ((0 : ℕ) : ℤ))
    (h19 : σ 19 = ((2 * es.length : ℕ) : ℤ)) (h21 : σ 21 = ((B + 5 : ℕ) : ℤ)) (hB64 : 64 ≤ B)
    (hinp : ∀ i (hi : i < es.length), σ (B + 5 + 2 * i) = (es[i].1 : ℤ) ∧
      σ (B + 5 + 2 * i + 1) = (es[i].2 : ℤ))
    (hz : ∀ u < n, σ (H + u) = 0) :
    Runs V (.whilelt 18 19 buildBody) σ (fun k σ' => k ≤ 24 * es.length + 1 ∧
      (∀ u < n, LL σ' (H + n) (H + 3 * n) (2 * es.length) (σ' (H + u)) (adjOf es u)) ∧
      (∀ j, j ≠ 18 → (j ≤ 20 ∨ 28 ≤ j) → (j < H ∨ H + 5 * n ≤ j) → σ' j = σ j)) := by
  refine r_whileP
    (fun p τ => ∃ i ≤ es.length, p = 24 * (es.length - i) ∧ τ 18 = ((2 * i : ℕ) : ℤ) ∧
      τ 21 = ((B + 5 + 2 * i : ℕ) : ℤ) ∧
      (∀ u < n, LL τ (H + n) (H + 3 * n) (2 * i) (τ (H + u)) (adjOf (es.take i) u)) ∧
      (∀ j, j ≠ 18 → (j ≤ 20 ∨ 28 ≤ j) → (j < H ∨ H + 5 * n ≤ j) → τ j = σ j))
    (24 * es.length)
    ⟨0, by omega, by omega, h18, h21, fun u hu => hz u hu, fun _ _ _ _ => rfl⟩ ?_ ?_
  · rintro p τ ⟨i, hi, hp, t18, t21, tll, tf⟩ hlt
    have t19 : τ 19 = ((2 * es.length : ℕ) : ℤ) := by
      rw [tf 19 (by omega) (by omega) (by omega), h19]
    have hil : i < es.length := by rw [t18, t19] at hlt; omega
    obtain ⟨a, ha⟩ : ∃ a, a = es[i].1 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = es[i].2 := ⟨_, rfl⟩
    have hab := hes es[i] (List.getElem_mem hil)
    rw [← ha, ← hb] at hab
    have t2 : τ 2 = ((1 : ℕ) : ℤ) := by rw [tf 2 (by omega) (by omega) (by omega), h2]
    have t6 : τ 6 = (H : ℤ) := by rw [tf 6 (by omega) (by omega) (by omega), h6]
    have t7 : τ 7 = ((H + n : ℕ) : ℤ) := by rw [tf 7 (by omega) (by omega) (by omega), h7]
    have t8 : τ 8 = ((H + 3 * n : ℕ) : ℤ) := by rw [tf 8 (by omega) (by omega) (by omega), h8]
    have ta : τ (B + 5 + 2 * i) = (a : ℤ) := by
      rw [tf _ (by omega) (by omega) (by omega), ha]; exact (hinp i hil).1
    have tb : τ (B + 5 + 2 * i + 1) = (b : ℤ) := by
      rw [tf _ (by omega) (by omega) (by omega), hb]; exact (hinp i hil).2
    unfold buildBody
    refine r_seq (r_loadN (B + 5 + 2 * i) (a : ℤ) t21 ta ?_)
    refine r_seq (r_addN (B + 5 + 2 * i) 1 (by simp (disch := omega) only [update_of_ne, t21])
      (by simp (disch := omega) only [update_of_ne, t2]) (by omega) ?_)
    refine r_seq (r_loadN (B + 5 + 2 * i + 1) (b : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, tb]) ?_)
    refine r_seq (r_addN (B + 5 + 2 * i + 1) 1
      (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, t2]) (by omega) ?_)
    refine r_name (fun υ hυ => ?_)
    have u22 : υ 22 = (a : ℤ) := by rw [hυ]; simp (disch := omega) only [update_of_ne, update_self]
    have u23 : υ 23 = (b : ℤ) := by rw [hυ]; simp (disch := omega) only [update_of_ne, update_self]
    have u21 : υ 21 = ((B + 5 + 2 * i + 1 + 1 : ℕ) : ℤ) := by rw [hυ, update_self]
    have uf : ∀ j, j ≠ 21 → j ≠ 22 → j ≠ 23 → υ j = τ j := by
      intro j j1 j2 j3
      rw [hυ]; simp (disch := omega) only [update_of_ne]
    clear hυ
    have ull : ∀ u < n, LL υ (H + n) (H + 3 * n) (2 * i) (υ (H + u)) (adjOf (es.take i) u) := by
      intro u hu
      rw [uf _ (by omega) (by omega) (by omega)]
      exact LL_frame (le_refl _) (fun e he => uf _ (by omega) (by omega) (by omega))
        (fun e he => uf _ (by omega) (by omega) (by omega)) _ _ (tll u hu)
    refine r_seq (link_spec hH hV 22 23 a b (2 * i) (adjOf (es.take i)) υ (Or.inl rfl) (Or.inr rfl)
      u22 u23 hab.1 hab.2 (by omega)
      (by rw [uf 2 (by omega) (by omega) (by omega), t2])
      (by rw [uf 6 (by omega) (by omega) (by omega), t6])
      (by rw [uf 7 (by omega) (by omega) (by omega), t7])
      (by rw [uf 8 (by omega) (by omega) (by omega), t8])
      (by rw [uf 18 (by omega) (by omega) (by omega), t18]) ull _ (fun χ c18 cll cf => ?_))
    have c : ∀ j, (j = 2 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 21 ∨ j = 22 ∨ j = 23) → χ j = υ j :=
      fun j hj => cf j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine link_spec hH hV 23 22 b a (2 * i + 1) _ χ (Or.inr rfl) (Or.inl rfl)
      (by rw [c 23 (by omega), u23]) (by rw [c 22 (by omega), u22]) hab.2 hab.1 (by omega)
      (by rw [c 2 (by omega), uf 2 (by omega) (by omega) (by omega), t2])
      (by rw [c 6 (by omega), uf 6 (by omega) (by omega) (by omega), t6])
      (by rw [c 7 (by omega), uf 7 (by omega) (by omega) (by omega), t7])
      (by rw [c 8 (by omega), uf 8 (by omega) (by omega) (by omega), t8])
      c18 cll _ (fun ψ p18 pll pf => ?_)
    refine ⟨24 * (es.length - (i + 1)), ⟨i + 1, by omega, rfl, ?_, ?_, ?_, ?_⟩, by omega⟩
    · rw [p18]; congr 1
    · rw [pf 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        c 21 (by omega), u21]
      congr 1
    · have e : adjOf (es.take (i + 1)) = push (push (adjOf (es.take i)) a b) b a := by
        rw [List.take_succ_eq_append_getElem hil, adjOf_snoc, ← ha, ← hb]
      rw [e, show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      exact pll
    · intro j j18 j1 j2
      rw [pf j j18 (by omega) (by omega) (by omega) (by omega) j2,
        cf j j18 (by omega) (by omega) (by omega) (by omega) j2,
        uf j (by omega) (by omega) (by omega)]
      exact tf j j18 j1 j2
  · rintro k p τ ⟨i, hi, hp, t18, t21, tll, tf⟩ hnlt hk
    have t19 : τ 19 = ((2 * es.length : ℕ) : ℤ) := by
      rw [tf 19 (by omega) (by omega) (by omega), h19]
    have hil : i = es.length := by rw [t18, t19] at hnlt; omega
    rw [hil, List.take_length] at tll
    exact ⟨by omega, tll, tf⟩

/-! ## All trees -/

/-- The vertices of the trees whose least vertex is `< s`. -/
def doneSet (n : ℕ) (T : ℕ → List ℕ) (s : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun v => ∃ t < s, v ∈ T t

section main
variable {n θ m H V : ℕ} {A : ℕ → List ℕ} {T : ℕ → List ℕ} {P S : ℕ → ℕ → ℕ}

theorem outUpto_succ (s : ℕ) : outUpto T P S θ (s + 1) =
    outUpto T P S θ s ++ if (∀ t' < s, s ∉ T t') then compOut T P S θ s else [] := by
  unfold outUpto
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem main_spec (hH : 64 ≤ H) (hV : H + 20 * n + 100 ≤ V) (hm : m ≤ n) (hθ : θ ≤ n)
    (I : Inst n A T P S) (σ : Regs) (b : Base n θ m H A σ) (O : Out n H [] σ)
    (h18 : σ 18 = ((0 : ℕ) : ℤ)) (hz : ∀ v < n, σ (H + 8 * n + v) = 0) :
    Runs V (.whilelt 18 3 mainBody) σ (fun k σ' => k ≤ 250 * n + 1 ∧
      Out n H (outUpto T P S θ n) σ' ∧ (outUpto T P S θ n).length ≤ n ∧
      Base n θ m H A σ') := by
  have hcard : ∀ s, (doneSet n T s).card ≤ n := fun s =>
    le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
  have h0 : doneSet n T 0 = ∅ := by
    unfold doneSet
    rw [Finset.filter_eq_empty_iff]
    rintro v _ ⟨t, ht, _⟩
    omega
  refine r_whileP
    (fun p τ => ∃ s ≤ n, p = 240 * (n - (doneSet n T s).card) + 10 * (n - s) ∧
      τ 18 = (s : ℤ) ∧ Base n θ m H A τ ∧ Out n H (outUpto T P S θ s) τ ∧
      (outUpto T P S θ s).length ≤ (doneSet n T s).card ∧
      (∀ v < n, τ (H + 8 * n + v) = if (∃ t < s, v ∈ T t) then 1 else 0))
    (250 * n) ?_ ?_ ?_
  · refine ⟨0, by omega, by rw [h0, Finset.card_empty]; omega, h18, b, O, by simp [outUpto], ?_⟩
    intro v hv
    rw [hz v hv, if_neg]
    rintro ⟨t, ht, _⟩
    omega
  · rintro p τ ⟨s, hs, hp, t18, bτ, tO, tlen, tdone⟩ hlt
    have hsn : s < n := by rw [t18, bτ.r3] at hlt; omega
    have R := I.rooted s hsn
    have hsT := root_mem R
    have t2 := bτ.r2
    have t12 := bτ.r12
    have t16 := bτ.r16
    unfold mainBody
    refine r_seq (r_addN (H + 8 * n) s t12 t18 (by omega) ?_)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = if (∃ t < s, s ∈ T t) then 1 else 0 := ⟨_, rfl⟩
    have tds : τ (H + 8 * n + s) = (d : ℤ) := by
      rw [tdone s hsn, hd]; split_ifs <;> rfl
    refine r_seq (r_loadN (H + 8 * n + s) (d : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, tds]) ?_)
    refine r_name (fun υ hυ => ?_)
    have u22 : υ 22 = (d : ℤ) := by rw [hυ, update_self]
    have uf : ∀ j, j ≠ 22 → j ≠ 24 → υ j = τ j := by
      intro j j1 j2
      rw [hυ]; simp (disch := omega) only [update_of_ne]
    clear hυ
    have bυ : Base n θ m H A υ := bτ.frame hH hm (fun a ha => uf a (by omega) (by omega))
    have u16 := bυ.r16
    have u18 : υ 18 = (s : ℤ) := by rw [uf 18 (by omega) (by omega), t18]
    have uO : Out n H (outUpto T P S θ s) υ := tO.frame (uf 14 (by omega) (by omega))
      (uf 15 (by omega) (by omega)) (fun a ha => uf a (by omega) (by omega))
    have udone : ∀ v < n, υ (H + 8 * n + v) = if (∃ t < s, v ∈ T t) then 1 else 0 := by
      intro v hv
      rw [uf _ (by omega) (by omega)]; exact tdone v hv
    refine r_seq (r_ifle ?_ ?_)
    · intro hle
      rw [u22, u16] at hle
      have hroot : ∀ t < s, s ∉ T t := by
        intro t ht hmem
        rw [if_pos ⟨t, ht, hmem⟩] at hd
        omega
      have hdisj : ∀ v ∈ T s, ¬ ∃ t < s, v ∈ T t := by
        rintro v hv ⟨t, ht, hvt⟩
        have htn : t < n := by omega
        have hvn := R.lt v hv
        have h1 : s ∈ T v := (I.comp s hsn v hv s).mpr hsT
        exact hroot t ht ((I.comp t htn v hvt s).mp h1)
      have hdone : doneSet n T (s + 1) = doneSet n T s ∪ (T s).toFinset := by
        unfold doneSet
        ext v
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro ⟨hv, t, ht, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
          · exact Or.inl ⟨hv, t, ht', h⟩
          · exact Or.inr h
        · rintro (⟨hv, t, ht, h⟩ | h)
          · exact ⟨hv, t, by omega, h⟩
          · exact ⟨R.lt v h, s, by omega, h⟩
      have hcd : (doneSet n T (s + 1)).card = (doneSet n T s).card + (T s).length := by
        rw [hdone, Finset.card_union_of_disjoint, List.toFinset_card_of_nodup R.nodup]
        rw [Finset.disjoint_right]
        intro v hv h
        rw [List.mem_toFinset] at hv
        exact hdisj v hv (Finset.mem_filter.mp h).2
      have hsum := hcard (s + 1)
      have hTpos : 0 < (T s).length := List.length_pos_of_mem hsT
      refine r_mono (handle_spec hH hV hm hθ I s hsn (outUpto T P S θ s) (by omega) υ bυ uO u18) ?_
      rintro k χ ⟨hk, cO, cdone, ck⟩
      have bχ : Base n θ m H A χ := bυ.frame hH hm (fun a ha => ck a (by omega))
      have c18 : χ 18 = (s : ℤ) := by rw [ck 18 (by omega), u18]
      refine r_addN s 1 c18 bχ.r2 (by omega) ?_
      have hout : outUpto T P S θ (s + 1) = outUpto T P S θ s ++ compOut T P S θ s := by
        rw [outUpto_succ, if_pos hroot]
      refine ⟨_, ⟨s + 1, by omega, rfl, update_self .., ?_, ?_, ?_, fun v hv => ?_⟩, ?_⟩
      · exact bχ.frame hH hm (fun a ha => update_of_ne (by omega) _ _)
      · rw [hout]
        exact cO.frame (update_of_ne (by omega) _ _) (update_of_ne (by omega) _ _)
          (fun a ha => update_of_ne (by omega) _ _)
      · rw [hout, List.length_append, hcd]
        have := compOut_length (θ := θ) I hsn
        omega
      · rw [update_of_ne (by omega), cdone v hv, udone v hv]
        by_cases h : v ∈ T s
        · rw [if_pos h, if_pos ⟨s, by omega, h⟩]
        · rw [if_neg h]
          have : (∃ t < s + 1, v ∈ T t) ↔ (∃ t < s, v ∈ T t) := by
            constructor
            · rintro ⟨t, ht, hvt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
              · exact ⟨t, ht', hvt⟩
              · exact absurd hvt h
            · rintro ⟨t, ht, hvt⟩
              exact ⟨t, by omega, hvt⟩
          simp only [this]
      · omega
    · intro hle
      rw [u22, u16] at hle
      have hex : ∃ t < s, s ∈ T t := by
        by_contra h
        rw [if_neg h] at hd
        omega
      have hiff : ∀ v, (∃ t < s + 1, v ∈ T t) ↔ (∃ t < s, v ∈ T t) := by
        intro v
        constructor
        · rintro ⟨t, ht, hvt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
          · exact ⟨t, ht', hvt⟩
          · obtain ⟨t', ht', h⟩ := hex
            exact ⟨t', ht', (I.comp t' (by omega) t h v).mp hvt⟩
        · rintro ⟨t, ht, hvt⟩
          exact ⟨t, by omega, hvt⟩
      have hdone : doneSet n T (s + 1) = doneSet n T s := by
        unfold doneSet
        exact Finset.filter_congr (fun v _ => hiff v)
      have hout : outUpto T P S θ (s + 1) = outUpto T P S θ s := by
        rw [outUpto_succ, if_neg, List.append_nil]
        intro h
        obtain ⟨t, ht, h'⟩ := hex
        exact h t ht h'
      refine r_skip ?_
      refine r_addN s 1 u18 bυ.r2 (by omega) ?_
      refine ⟨_, ⟨s + 1, by omega, rfl, update_self .., ?_, ?_, ?_, fun v hv => ?_⟩, ?_⟩
      · exact bυ.frame hH hm (fun a ha => update_of_ne (by omega) _ _)
      · rw [hout]
        exact uO.frame (update_of_ne (by omega) _ _) (update_of_ne (by omega) _ _)
          (fun a ha => update_of_ne (by omega) _ _)
      · rw [hout, hdone]; exact tlen
      · rw [update_of_ne (by omega), udone v hv]
        simp only [hiff v]
      · rw [hdone]; omega
  · rintro k p τ ⟨s, hs, hp, t18, bτ, tO, tlen, tdone⟩ hnlt hk
    have hsn : s = n := by rw [t18, bτ.r3] at hnlt; omega
    rw [hsn] at tO tlen
    exact ⟨by omega, tO, le_trans tlen (hcard n), bτ⟩

end main

/-! ## The output -/

theorem encode_length (l : List (ℕ × ℕ × ℕ)) : (encode l).length = 3 * l.length + 1 := by
  unfold encode
  rw [List.length_cons, List.length_flatMap]
  simp [Nat.mul_comm]

theorem triple_get (l : List (ℕ × ℕ × ℕ)) (i : ℕ) (hi : i < l.length) (r : ℕ) (hr : r < 3) :
    (l.flatMap fun t => [(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)])[3 * i + r]? =
      [(l[i].1 : ℤ), (l[i].2.1 : ℤ), (l[i].2.2 : ℤ)][r]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      rw [List.flatMap_cons, List.getElem?_append_left (by simpa using hr)]
      simp
    | succ i =>
      rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega),
        show 3 * (i + 1) + r - [(a.1 : ℤ), (a.2.1 : ℤ), (a.2.2 : ℤ)].length = 3 * i + r by
          simp; omega]
      exact ih i (by simpa using hi)

/-! ## The whole main part -/

theorem mainPart_spec {n θ V B : ℕ} {es : List (ℕ × ℕ)} {T : ℕ → List ℕ} {P S : ℕ → ℕ → ℕ}
    (I : Inst n (adjOf es) T P S) (hθ : θ ≤ n) (hm : es.length ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (σ : Regs) (hB : 64 ≤ B)
    (hV : B + (4 + 2 * es.length) + 32 + 20 * n + 100 ≤ V)
    (h0 : σ 0 = ((4 + 2 * es.length : ℕ) : ℤ)) (h1 : σ 1 = (B : ℤ))
    (hn : σ (B + 1) = (n : ℤ)) (hth : σ (B + 3) = (θ : ℤ))
    (hlen : σ (B + 4) = (es.length : ℤ))
    (hinp : ∀ i (hi : i < es.length), σ (B + 5 + 2 * i) = (es[i].1 : ℤ) ∧
      σ (B + 5 + 2 * i + 1) = (es[i].2 : ℤ))
    (hz : ∀ a, B + (4 + 2 * es.length) + 32 ≤ a → σ a = 0) :
    Runs V mainPart σ (fun k σ' => k ≤ 280 * n + 50 ∧ ∃ O : ℕ, σ' 1 = (O : ℤ) ∧
      σ' O = ((encode (outUpto T P S θ n)).length : ℤ) ∧
      64 ≤ O ∧ (encode (outUpto T P S θ n)).length + 32 < O ∧
      O + (encode (outUpto T P S θ n)).length + 40 ≤ V ∧
      (encode (outUpto T P S θ n)).length ≤ 3 * n + 1 ∧
      ∀ j (hj : j < (encode (outUpto T P S θ n)).length),
        σ' (O + 1 + j) = (encode (outUpto T P S θ n))[j]) := by
  obtain ⟨H, hH⟩ : ∃ H, H = B + (4 + 2 * es.length) + 32 := ⟨_, rfl⟩
  rw [← hH] at hz hV
  have hH64 : 64 ≤ H := by omega
  unfold mainPart
  refine r_seq (r_mono (Q := fun k τ => k = 29 ∧ τ 2 = ((1 : ℕ) : ℤ) ∧ τ 3 = (n : ℤ) ∧
      τ 4 = (θ : ℤ) ∧ τ 6 = (H : ℤ) ∧ τ 7 = ((H + n : ℕ) : ℤ) ∧ τ 8 = ((H + 3 * n : ℕ) : ℤ) ∧
      τ 9 = ((H + 5 * n : ℕ) : ℤ) ∧ τ 10 = ((H + 6 * n : ℕ) : ℤ) ∧
      τ 11 = ((H + 7 * n : ℕ) : ℤ) ∧ τ 12 = ((H + 8 * n : ℕ) : ℤ) ∧
      τ 13 = ((H + 9 * n + 40 : ℕ) : ℤ) ∧ τ 14 = ((H + 9 * n + 42 : ℕ) : ℤ) ∧
      τ 15 = ((0 : ℕ) : ℤ) ∧ τ 16 = ((0 : ℕ) : ℤ) ∧ τ 17 = ((2 * θ : ℕ) : ℤ) ∧
      τ 18 = ((0 : ℕ) : ℤ) ∧ τ 19 = ((2 * es.length : ℕ) : ℤ) ∧ τ 21 = ((B + 5 : ℕ) : ℤ) ∧
      (∀ a, 32 ≤ a → τ a = σ a)) ?_ ?_)
  · unfold setup
    refine r_seq (r_constN 1 (by omega) ?_)
    refine r_seq (r_constN 0 (by omega) ?_)
    refine r_seq (r_addN B 1 (by simp (disch := omega) only [update_of_ne, h1])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (B + 1) (n : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, hn]) ?_)
    refine r_seq (r_addN (B + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_addN (B + 1 + 1) 1 (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (B + 3) (θ : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, hth]) ?_)
    refine r_seq (r_addN (B + 1 + 1 + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (B + 4) (es.length : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, hlen]) ?_)
    refine r_seq (r_addN (B + 4) 1 (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_addN B (4 + 2 * es.length) (by simp (disch := omega) only [update_of_ne, h1])
      (by simp (disch := omega) only [update_of_ne, h0]) (by omega) ?_)
    refine r_seq (r_constN 32 (by omega) ?_)
    refine r_seq (r_addN (B + (4 + 2 * es.length)) 32
      (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    rw [← hH]
    refine r_seq (r_addN H n (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_addN n n (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_addN (H + n) (n + n) (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    rw [show H + n + (n + n) = H + 3 * n by omega]
    refine r_seq (r_addN (H + 3 * n) (n + n) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    rw [show H + 3 * n + (n + n) = H + 5 * n by omega]
    refine r_seq (r_addN (H + 5 * n) n (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    rw [show H + 5 * n + n = H + 6 * n by omega]
    refine r_seq (r_addN (H + 6 * n) n (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    rw [show H + 6 * n + n = H + 7 * n by omega]
    refine r_seq (r_addN (H + 7 * n) n (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    rw [show H + 7 * n + n = H + 8 * n by omega]
    refine r_seq (r_constN 40 (by omega) ?_)
    refine r_seq (r_addN (H + 8 * n) n (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_addN (H + 8 * n + n) 40 (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    rw [show H + 8 * n + n + 40 = H + 9 * n + 40 by omega]
    refine r_seq (r_constN 2 (by omega) ?_)
    refine r_seq (r_addN (H + 9 * n + 40) 2 (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    rw [show H + 9 * n + 40 + 2 = H + 9 * n + 42 by omega]
    refine r_seq (r_constN 0 (by omega) ?_)
    refine r_seq (r_addN θ θ (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_constN 0 (by omega) ?_)
    refine r_addN es.length es.length (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_
    rw [show θ + θ = 2 * θ by omega, show es.length + es.length = 2 * es.length by omega,
      show B + 4 + 1 = B + 5 by omega]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun a ha => ?_⟩
    all_goals simp (disch := omega) only [update_of_ne, update_self]
  rintro k0 τ ⟨hk0, t2, t3, t4, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
    t21, tf⟩
  have tz : ∀ a, H ≤ a → τ a = 0 := fun a ha => by rw [tf a (by omega)]; exact hz a ha
  refine r_seq (r_mono (build_spec (B := B) hH64 hV es hm hes (by omega) τ t2 t6 t7 t8 t18 t19 t21
    hB (fun i hi => by rw [tf _ (by omega), tf _ (by omega)]; exact hinp i hi)
    (fun u hu => tz _ (by omega))) ?_)
  rintro k1 υ ⟨hk1, ull, uf⟩
  have ur : ∀ a, (a ≤ 17 ∨ a = 19 ∨ a = 20) → υ a = τ a := fun a ha =>
    uf a (by omega) (by omega) (by omega)
  have uhi : ∀ a, H + 5 * n ≤ a → υ a = 0 := fun a ha => by
    rw [uf a (by omega) (by omega) (by omega)]; exact tz a (by omega)
  refine r_seq (r_constN 0 (by omega) ?_)
  refine r_name (fun χ hχ => ?_)
  have c18 : χ 18 = ((0 : ℕ) : ℤ) := by rw [hχ, update_self]
  have cf : ∀ a, a ≠ 18 → χ a = υ a := fun a ha => by rw [hχ, update_of_ne ha]
  clear hχ
  have c : ∀ a, a ≤ 17 → χ a = τ a := fun a ha => by rw [cf a (by omega), ur a (by omega)]
  have bχ : Base n θ es.length H (adjOf es) χ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun u hu => ?_⟩
    · rw [c 2 (by omega), t2]
    · rw [c 3 (by omega), t3]
    · rw [c 4 (by omega), t4]
    · rw [c 6 (by omega), t6]
    · rw [c 7 (by omega), t7]
    · rw [c 8 (by omega), t8]
    · rw [c 9 (by omega), t9]
    · rw [c 10 (by omega), t10]
    · rw [c 11 (by omega), t11]
    · rw [c 12 (by omega), t12]
    · rw [c 13 (by omega), t13]
    · rw [c 16 (by omega), t16]; rfl
    · rw [c 17 (by omega), t17]
    · rw [cf _ (by omega)]
      exact LL_frame (le_refl _) (fun e he => cf _ (by omega)) (fun e he => cf _ (by omega))
        _ _ (ull u hu)
  have cO : Out n H [] χ := by
    refine ⟨?_, ?_, fun i hi => by simp at hi⟩
    · rw [c 14 (by omega), t14]; rfl
    · rw [c 15 (by omega), t15]; rfl
  refine r_seq (r_mono (main_spec hH64 hV hm hθ I χ bχ cO c18
    (fun v hv => by rw [cf _ (by omega)]; exact uhi _ (by omega))) ?_)
  rintro k2 ψ ⟨hk2, pO, plen, bψ⟩
  obtain ⟨out, hout⟩ : ∃ out, out = outUpto T P S θ n := ⟨_, rfl⟩
  rw [← hout] at pO plen ⊢
  have p2 := bψ.r2
  have p13 := bψ.r13
  have p14 := pO.ptr
  have p15 := pO.cnt
  obtain ⟨O, hO⟩ : ∃ O, O = H + 9 * n + 40 := ⟨_, rfl⟩
  rw [← hO] at p13
  have p14' : ψ 14 = ((O + 2 + 3 * out.length : ℕ) : ℤ) := by rw [p14]; congr 1; omega
  have elen := encode_length out
  unfold finish
  refine r_seq (r_addN O 1 p13 p2 (by omega) ?_)
  refine r_seq (r_storeN (O + 1) (out.length : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, p15]) ?_)
  refine r_seq (r_subN (O + 2 + 3 * out.length) O
    (by simp (disch := omega) only [update_of_ne, p14'])
    (by simp (disch := omega) only [update_of_ne, p13]) (by omega) (by omega) ?_)
  rw [show O + 2 + 3 * out.length - O = 2 + 3 * out.length by omega]
  refine r_seq (r_subN (2 + 3 * out.length) 1 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, p2]) (by omega) (by omega) ?_)
  rw [show 2 + 3 * out.length - 1 = 3 * out.length + 1 by omega]
  refine r_seq (r_storeN O ((3 * out.length + 1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, p13])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_copy ?_
  refine ⟨by omega, O, ?_, ?_, by omega, by omega, by omega, by omega, fun j hj => ?_⟩
  · simp (disch := omega) only [update_of_ne, update_self, p13]
  · simp (disch := omega) only [update_of_ne, update_self]
    rw [elen]
  · rw [elen] at hj
    simp (disch := omega) only [update_of_ne]
    cases j with
    | zero =>
      simp (disch := omega) only [add_zero, update_of_ne, update_self]
      rfl
    | succ j =>
      obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 3 ∧ j = 3 * i + r :=
        ⟨j / 3, j % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 3).symm⟩
      have hi : i < out.length := by omega
      simp (disch := omega) only [update_of_ne]
      have hc := pO.cell i hi
      have e := triple_get out i hi r hr
      have e' : (encode out)[3 * i + r + 1]? =
          [(out[i].1 : ℤ), (out[i].2.1 : ℤ), (out[i].2.2 : ℤ)][r]? := by
        unfold encode
        rw [List.getElem?_cons_succ]
        exact e
      rw [List.getElem?_eq_getElem (by omega)] at e'
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr' with rfl | rfl | rfl
      · rw [show O + 1 + (3 * i + 0 + 1) = H + 9 * n + 42 + 3 * i by omega, hc.1]
        exact (Option.some.inj e').symm
      · rw [show O + 1 + (3 * i + 1 + 1) = H + 9 * n + 42 + 3 * i + 1 by omega, hc.2.1]
        exact (Option.some.inj e').symm
      · rw [show O + 1 + (3 * i + 2 + 1) = H + 9 * n + 42 + 3 * i + 2 by omega, hc.2.2]
        exact (Option.some.inj e').symm

/-! ## The whole program -/

/-- On the registers of the input `[n, k, θ, m, u₁, v₁, …, u_m, v_m]`, whose edges form a forest
(in the sense that a rooted structure exists), the program writes the abstract output in linear time
with all values bounded by `1000 · (n + 2)`. -/
theorem chk_prog_spec (n k θ : ℕ) (es : List (ℕ × ℕ)) (T : ℕ → List ℕ) (P S : ℕ → ℕ → ℕ)
    (I : Inst n (adjOf es) T P S) (hk : k ≤ n) (hθ : θ ≤ n) (hm : es.length ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (σ : Regs)
    (h0 : σ 0 = ((4 + 2 * es.length : ℕ) : ℤ)) (h1 : σ 1 = (n : ℤ)) (h2 : σ 2 = (k : ℤ))
    (h3 : σ 3 = (θ : ℤ)) (h4 : σ 4 = (es.length : ℤ))
    (hinp : ∀ i (hi : i < es.length), σ (5 + 2 * i) = (es[i].1 : ℤ) ∧
      σ (6 + 2 * i) = (es[i].2 : ℤ))
    (hz : ∀ a, 4 + 2 * es.length < a → σ a = 0) (hb : Bounded (1000 * (n + 2)) σ) :
    Runs (1000 * (n + 2)) prog σ (fun t σ' => t ≤ 1000 * n + 1000 ∧
      σ' 0 = ((encode (outUpto T P S θ n)).length : ℤ) ∧
      ∀ i (hi : i < (encode (outUpto T P S θ n)).length),
        σ' (i + 1) = (encode (outUpto T P S θ n))[i]) := by
  obtain ⟨V, hV⟩ : ∃ V, V = 1000 * (n + 2) := ⟨_, rfl⟩
  rw [← hV] at hb ⊢
  unfold prog
  refine r_seq (relocate_spec σ (4 + 2 * es.length) k (by omega) h0 h2 hb (by omega) _ ?_)
  intro k1 σ1 B hk1 hB h10 h11 hcopy hzero hb1
  have g : ∀ p ≤ 4 + 2 * es.length, σ1 (B + p) = σ p := fun p hp => hcopy p (Or.inl hp)
  refine r_seq (r_mono (r_bounded hb1 (mainPart_spec (n := n) (θ := θ) (V := V) (B := B) I hθ hm hes
    σ1 (by omega) (by omega) h10 h11 (by rw [g 1 (by omega), h1]) (by rw [g 3 (by omega), h3])
    (by rw [g 4 (by omega), h4]) (fun i hi => ?_) (fun a ha => ?_))) ?_)
  · rw [show B + 5 + 2 * i + 1 = B + (6 + 2 * i) by omega,
      show B + 5 + 2 * i = B + (5 + 2 * i) by omega, g _ (by omega), g _ (by omega)]
    exact hinp i hi
  · exact hzero a ha (hz a (by omega))
  rintro k2 σ2 ⟨⟨hk2, O, o1, oc, o64, olt, oV, olen, ocell⟩, hb2⟩
  refine writeOut_spec σ2 O _ o1 oc o64 olt hb2 oV _ (fun k3 σ3 hk3 w0 wj => ?_)
  refine ⟨by omega, w0, fun i hi => ?_⟩
  rw [wj (i + 1) (by omega) (by omega), show O + (i + 1) = O + 1 + i by omega]
  exact ocell i hi

end MinDegST.Theta
end

theorem solution : type_of% @MinDegST.Theta.chk_prog_spec := @MinDegST.Theta.chk_prog_spec
