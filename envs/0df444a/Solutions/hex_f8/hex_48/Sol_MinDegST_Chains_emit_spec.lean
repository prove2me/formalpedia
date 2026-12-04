-- Prove2me | solution 1 for MinDegST.Chains.emit_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T23:55:08.883968+00:00
-- url     : https://prove2.me/submissions/029c9a00-83df-4c96-b9e3-5ad520bd6d11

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
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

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
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

theorem mem_addEdge (g : ℕ → List ℕ) (a b v w : ℕ) :
    w ∈ addEdge g a b v ↔ w ∈ g v ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
  unfold addEdge
  by_cases hb : v = b
  · subst hb
    by_cases ha : v = a
    · subst ha; simp [or_comm]
    · simp [ha, or_comm]
  · by_cases ha : v = a
    · subst ha; simp [hb, or_comm]
    · simp [ha, hb]

theorem nbrFrom_snoc (g : ℕ → List ℕ) (e : ℕ × ℕ) (es) :
    nbrFrom g (es ++ [e]) = addEdge (nbrFrom g es) e.1 e.2 := by
  simp [nbrFrom]

theorem mem_nbr (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ nbr es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  unfold nbr
  induction es using List.reverseRecOn with
  | nil => simp [nbrFrom]
  | append_singleton es e ih =>
    obtain ⟨a, b⟩ := e
    rw [nbrFrom_snoc, mem_addEdge, ih]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    tauto

theorem nbr_lt {es : List (ℕ × ℕ)} {n : ℕ} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {v w : ℕ}
    (hw : w ∈ nbr es v) : w < n := by
  rcases (mem_nbr _ _ _).1 hw with h1 | h1
  · exact (h _ h1).2
  · exact (h _ h1).1

theorem Arr.frame {σ σ' : Regs} {a len : ℕ} {f : ℕ → ℕ} (h : Arr σ a len f)
    (e : ∀ x, a ≤ x → x < a + len → σ' x = σ x) : Arr σ' a len f := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

theorem Seg.frame {σ σ' : Regs} {a : ℕ} {l : List ℕ} (h : Seg σ a l)
    (e : ∀ x, a ≤ x → x < a + l.length → σ' x = σ x) : Seg σ' a l := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

theorem Regs0.frame {n k m H : ℕ} {σ σ' : Regs} (h : Regs0 n k m H σ) (e : ∀ a < 34, σ' a = σ a) :
    Regs0 n k m H σ' := by
  obtain ⟨a, b, c, d, f, g, i, j, k', l, m', n', o, p, q, r, s, t, u, v, w⟩ := h
  constructor <;> (rw [e _ (by omega)]; assumption)

theorem nodup_length_le {l : List ℕ} {n : ℕ} (h : l.Nodup) (hlt : ∀ v ∈ l, v < n) :
    l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup h]
  have : l.toFinset ⊆ Finset.range n := fun v hv =>
    Finset.mem_range.2 (hlt v (List.mem_toFinset.1 hv))
  simpa using Finset.card_le_card this

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

theorem Good.regle {D : Data} {reg pc : ℕ → ℕ} (g : Good D reg pc) (v : ℕ) :
    reg v ≤ D.rg.length := by
  by_cases h : reg v = 0
  · omega
  · obtain ⟨j, hj, e, _⟩ := g.code.to_mem v h
    omega

section
variable {D : Data} {reg pc : ℕ → ℕ} {H lo free V : ℕ} {T : Tab} {ord : List ℕ} {σ σ' : Regs}

end

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

variable {D : Data} {reg pc : ℕ → ℕ} {H lo free V : ℕ}

theorem walk_length (D : Data) (reg : ℕ → ℕ) (T : Tab) : ∀ f o, (walk D reg T f o).length ≤ f := by
  intro f
  induction f with
  | zero => intro o; simp [walk]
  | succ f ih =>
    intro o
    rw [walk]
    split_ifs
    · simp
    · exact Nat.succ_le_succ (ih _)
    · exact le_trans (ih _) (Nat.le_succ _)

theorem walk_node {T : Tab} {f v : ℕ} (hv : v < D.n) (hf : f ≠ 0) :
    walk D reg T f v = walk D reg T (f - 1) (obj D.n reg (T.down v)) := by
  cases f with
  | zero => exact absurd rfl hf
  | succ f => rw [walk, if_neg (by omega)]; rfl

theorem walk_reg {T : Tab} {f j : ℕ} (hf : f ≠ 0) :
    walk D reg T f (D.n + j) = (T.ew j, T.ez j) ::
      (if T.dist (D.n + j) ≤ 2 then [] else walk D reg T (f - 1) (T.ez j)) := by
  cases f with
  | zero => exact absurd rfl hf
  | succ f => rw [walk, if_pos (by omega), Nat.add_sub_cancel_left]; rfl

theorem sel_snoc (B : ℕ) (dist : ℕ → ℕ) (x : ℕ) : ∀ (l : List ℕ) (tot : ℕ),
    sel B dist tot (l ++ [x]) = sel B dist tot l ++
      (if tot + (l.map dist).sum + dist x ≤ B then [x] else []) := by
  intro l
  induction l with
  | nil => intro tot; simp [sel]
  | cons a t ih =>
    intro tot
    simp only [List.cons_append, sel, ih, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    split_ifs <;> simp

theorem sel_sum (B : ℕ) (dist : ℕ → ℕ) : ∀ (l : List ℕ) (tot : ℕ),
    ((sel B dist tot l).map dist).sum ≤ B - tot := by
  intro l
  induction l with
  | nil => intro tot; simp [sel]
  | cons a t ih =>
    intro tot
    rw [sel]
    split_ifs with h
    · have := ih (tot + dist a)
      rw [List.map_cons, List.sum_cons]; omega
    · have := ih (tot + dist a)
      omega

theorem sel_sublist (B : ℕ) (dist : ℕ → ℕ) : ∀ (l : List ℕ) (tot : ℕ),
    (sel B dist tot l).Sublist l := by
  intro l
  induction l with
  | nil => intro tot; simp [sel]
  | cons a t ih =>
    intro tot
    rw [sel]
    split_ifs
    · exact (ih _).cons₂ _
    · exact (ih _).cons _

variable {ent : ℕ → ℕ} {T : Tab} {ord : List ℕ} {O : ℕ}

structure WState (D : Data) (reg : ℕ → ℕ) (T : Tab) (ord : List ℕ) (H s o : ℕ) (σ0 : Regs)
    (v : ℕ) (acc : List (ℕ × ℕ)) (σ : Regs) : Prop where
  mem : v ∈ ord
  eq : acc ++ walk D reg T (T.dist v) v = chainOf D reg T o
  len : acc.length + T.dist v ≤ T.dist o
  r70 : σ 70 = (v : ℤ)
  r71 : σ 71 = (s : ℤ)
  r61 : σ 61 = ((s + 1 + acc.length : ℕ) : ℤ)
  r72 : σ 72 = (acc.length : ℤ)
  r73 : σ 73 = 0
  ws : Seg σ (s + 1) (acc.map Prod.fst)
  zs : Seg σ (H + 15 * D.n) (acc.map Prod.snd)
  fr : ∀ a, a ≠ 61 → (a < 70 ∨ 81 ≤ a) → (a < H + 15 * D.n ∨ H + 18 * D.n ≤ a) →
    (a < s + 1 ∨ s + 1 + T.dist o ≤ a) → σ a = σ0 a

set_option maxHeartbeats 2000000 in
theorem walkLoop_spec (g : Good D reg pc) (L : ELay D H O V) {σ0 σ : Regs}
    (p : EPre D reg ent T ord H O σ0) (cert : Cert D reg pc T ord) {s o v : ℕ}
    (hs : O ≤ s) (hsO : s + 1 + 2 * T.dist o ≤ O + 36 * D.n + 1) (ho : o ∈ ord)
    {acc : List (ℕ × ℕ)} (h : WState D reg T ord H s o σ0 v acc σ) :
    Runs V (.whilelt 73 10 walkBody) σ (fun t σ' => t ≤ 30 * T.dist o + 1 ∧
      σ' 71 = (s : ℤ) ∧ σ' 72 = ((chainOf D reg T o).length : ℤ) ∧
      σ' 61 = ((s + 1 + (chainOf D reg T o).length : ℕ) : ℤ) ∧
      Seg σ' (s + 1) ((chainOf D reg T o).map Prod.fst) ∧
      Seg σ' (H + 15 * D.n) ((chainOf D reg T o).map Prod.snd) ∧
      (∀ a, a ≠ 61 → (a < 70 ∨ 81 ≤ a) → (a < H + 15 * D.n ∨ H + 18 * D.n ≤ a) →
        (a < s + 1 ∨ s + 1 + T.dist o ≤ a) → σ' a = σ0 a)) := by
  have hH := L.hH
  have hO := L.hO
  have hV := L.hV
  have hq := g.qn
  have n1 := g.n1
  have cc := p.c
  have olen : T.dist o ≤ 2 * D.n + 1 := by
    have a := cert.dle o ho
    have b := nodup_length_le cert.nodup cert.lt
    omega
  -- state of the loop: running, or finished
  refine r_whileP (fun P τ =>
      (∃ v acc, WState D reg T ord H s o σ0 v acc τ ∧ P = 30 * T.dist v) ∨
      (P = 0 ∧ τ 73 = 1 ∧ τ 71 = (s : ℤ) ∧ τ 72 = ((chainOf D reg T o).length : ℤ) ∧
        τ 61 = ((s + 1 + (chainOf D reg T o).length : ℕ) : ℤ) ∧
        Seg τ (s + 1) ((chainOf D reg T o).map Prod.fst) ∧
        Seg τ (H + 15 * D.n) ((chainOf D reg T o).map Prod.snd) ∧
        τ 10 = 1 ∧
        (∀ a, a ≠ 61 → (a < 70 ∨ 81 ≤ a) → (a < H + 15 * D.n ∨ H + 18 * D.n ≤ a) →
          (a < s + 1 ∨ s + 1 + T.dist o ≤ a) → τ a = σ0 a)))
    (30 * T.dist v) (Or.inl ⟨v, acc, h, rfl⟩) ?_ ?_
  swap
  · rintro k P τ hI hnlt hk
    rcases hI with ⟨v', acc', w, _⟩ | ⟨_, h73, h71, h72, h61, hws, hzs, h10, fr⟩
    · refine absurd ?_ hnlt
      have t10 : τ 10 = ((1 : ℕ) : ℤ) := by
        rw [w.fr 10 (by omega) (by omega) (by omega) (by omega)]; exact cc.r10
      rw [w.r73, t10]; decide
    · have := h.len
      exact ⟨by omega, h71, h72, h61, hws, hzs, fr⟩
  rintro P τ hI hlt
  rcases hI with ⟨v, acc, w, rfl⟩ | ⟨_, h73, _, _, _, _, _, h10, _⟩
  swap
  · rw [h73, h10] at hlt
    exact absurd hlt (lt_irrefl _)
  have vlt : v < D.n + D.rg.length := cert.lt v w.mem
  have two := cert.two v w.mem
  have acclen := w.len
  have low : ∀ a, a < 60 → τ a = σ0 a := fun a ha =>
    w.fr a (by omega) (by omega) (by omega) (by omega)
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by rw [low 10 (by omega)]; exact cc.r10
  have t11 : τ 11 = ((0 : ℕ) : ℤ) := by rw [low 11 (by omega)]; exact cc.r11
  have t12 : τ 12 = ((2 : ℕ) : ℤ) := by rw [low 12 (by omega)]; exact cc.r12
  have t13 : τ 13 = (D.n : ℤ) := by rw [low 13 (by omega)]; exact cc.r13
  have arr : ∀ a, H ≤ a → a < H + 15 * D.n → τ a = σ0 a := fun a a1 a2 =>
    w.fr a (by omega) (by omega) (by omega) (by omega)
  unfold walkBody
  refine r_ifle (fun hc => ?_) (fun hc => ?_)
  · -- a region
    rw [t13, w.r70] at hc
    have nv : D.n ≤ v := by exact_mod_cast hc
    obtain ⟨j, hj⟩ : ∃ j, v = D.n + j := ⟨v - D.n, by omega⟩
    have jl : j < D.rg.length := by omega
    obtain ⟨_, _, snd⟩ := cert.snd_reg j jl (hj ▸ w.mem)
    have zn : T.ez j < D.n := by
      obtain ⟨a, b, _⟩ := cert.snd_reg j jl (hj ▸ w.mem)
      exact nbr_lt g.eslt b
    have ewn : T.ew j < D.n :=
      g.rgl _ (List.getElem_mem jl) _ (cert.snd_reg j jl (hj ▸ w.mem)).1
    have cew : τ (H + 8 * D.n + j) = (T.ew j : ℤ) := by
      rw [arr _ (by omega) (by omega)]; exact p.ew j jl
    have cez : τ (H + 9 * D.n + j) = (T.ez j : ℤ) := by
      rw [arr _ (by omega) (by omega)]; exact p.ez j jl
    have cd : τ (H + 11 * D.n + v) = (T.dist v : ℤ) := by
      rw [arr _ (by omega) (by omega)]; exact p.dist v vlt
    have alen : acc.length < T.dist o := by omega
    unfold walkReg
    refine r_seq (r_subN v D.n w.r70 t13 nv (by omega) ?_)
    have ej : v - D.n = j := by omega
    rw [ej]
    refine r_seq (r_addN (H + 8 * D.n) j (by simp (disch := omega) only [update_of_ne, low, cc.r28])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 8 * D.n + j) (T.ew j : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, cew]) ?_)
    refine r_seq (r_storeN (s + 1 + acc.length) (T.ew j : ℤ)
      (by simp (disch := omega) only [update_of_ne, w.r61])
      (by simp (disch := omega) only [update_self]) ?_)
    refine r_seq (r_addN (s + 1 + acc.length) 1 (by simp (disch := omega) only [update_of_ne, w.r61])
      (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
    refine r_seq (r_addN (H + 9 * D.n) j
      (by simp (disch := omega) only [update_of_ne, low, cc.r29])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 9 * D.n + j) (T.ez j : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, cez]) ?_)
    refine r_seq (r_addN (H + 15 * D.n) acc.length
      (by simp (disch := omega) only [update_of_ne, low, cc.r33])
      (by simp (disch := omega) only [update_of_ne, w.r72]) (by omega) ?_)
    refine r_seq (r_storeN (H + 15 * D.n + acc.length) (T.ez j : ℤ)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
    refine r_seq (r_addN acc.length 1 (by simp (disch := omega) only [update_of_ne, w.r72])
      (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
    refine r_seq (r_addN (H + 11 * D.n) v
      (by simp (disch := omega) only [update_of_ne, low, cc.r31])
      (by simp (disch := omega) only [update_of_ne, w.r70]) (by omega) ?_)
    refine r_seq (r_loadN (H + 11 * D.n + v) (T.dist v : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, cd]) ?_)
    set τ1 := update (update (update (update (update (update (update (update (update (update (update
      (update τ 76 (j : ℤ)) 77 ((H + 8 * D.n + j : ℕ) : ℤ)) 77 (T.ew j : ℤ)) (s + 1 + acc.length)
      (T.ew j : ℤ)) 61 ((s + 1 + acc.length + 1 : ℕ) : ℤ)) 78 ((H + 9 * D.n + j : ℕ) : ℤ)) 78
      (T.ez j : ℤ)) 79 ((H + 15 * D.n + acc.length : ℕ) : ℤ)) (H + 15 * D.n + acc.length)
      (T.ez j : ℤ)) 72 ((acc.length + 1 : ℕ) : ℤ)) 80 ((H + 11 * D.n + v : ℕ) : ℤ)) 80
      (T.dist v : ℤ) with hτ1
    have p1 : ∀ a, a ≠ 61 → (a < 70 ∨ 81 ≤ a) → a ≠ s + 1 + acc.length →
        a ≠ H + 15 * D.n + acc.length → τ1 a = τ a := by
      intro a a1 a2 a3 a4
      rw [hτ1]
      repeat rw [update_of_ne (by omega)]
    have q61 : τ1 61 = ((s + 1 + (acc.length + 1) : ℕ) : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]; congr 1
    have q70 : τ1 70 = (v : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne]; exact w.r70
    have q71 : τ1 71 = (s : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne]; exact w.r71
    have q72 : τ1 72 = ((acc.length + 1 : ℕ) : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q73 : τ1 73 = 0 := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne]; exact w.r73
    have q78 : τ1 78 = (T.ez j : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q80 : τ1 80 = (T.dist v : ℤ) := by rw [hτ1, update_self]
    have qws : τ1 (s + 1 + acc.length) = (T.ew j : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have qzs : τ1 (H + 15 * D.n + acc.length) = (T.ez j : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    clear_value τ1
    have ws1 : Seg τ1 (s + 1) ((acc ++ [(T.ew j, T.ez j)]).map Prod.fst) := by
      intro i hi
      rw [List.map_append, List.length_append] at hi
      simp only [List.length_map, List.map_cons, List.map_nil, List.length_singleton] at hi
      simp only [List.map_append, List.map_cons, List.map_nil]
      by_cases c : i < acc.length
      · rw [List.getElem_append_left (by simpa using c), p1 _ (by omega) (by omega) (by omega)
          (by omega)]
        exact w.ws i (by simpa using c)
      · have : i = acc.length := by omega
        subst this
        rw [qws, List.getElem_append_right (by simp)]
        simp
    have zs1 : Seg τ1 (H + 15 * D.n) ((acc ++ [(T.ew j, T.ez j)]).map Prod.snd) := by
      intro i hi
      rw [List.map_append, List.length_append] at hi
      simp only [List.length_map, List.map_cons, List.map_nil, List.length_singleton] at hi
      simp only [List.map_append, List.map_cons, List.map_nil]
      by_cases c : i < acc.length
      · rw [List.getElem_append_left (by simpa using c), p1 _ (by omega) (by omega) (by omega)
          (by omega)]
        exact w.zs i (by simpa using c)
      · have : i = acc.length := by omega
        subst this
        rw [qzs, List.getElem_append_right (by simp)]
        simp
    have fr1 : ∀ a, a ≠ 61 → (a < 70 ∨ 81 ≤ a) → (a < H + 15 * D.n ∨ H + 18 * D.n ≤ a) →
        (a < s + 1 ∨ s + 1 + T.dist o ≤ a) → τ1 a = σ0 a := by
      intro a a1 a2 a3 a4
      rw [p1 a a1 a2 (by omega) (by omega)]
      exact w.fr a a1 a2 a3 a4
    have eqv : acc ++ walk D reg T (T.dist v) v = chainOf D reg T o := w.eq
    have wv : walk D reg T (T.dist v) v = (T.ew j, T.ez j) ::
        (if T.dist v ≤ 2 then [] else walk D reg T (T.dist v - 1) (T.ez j)) := by
      have h0 : T.dist v ≠ 0 := by omega
      conv_lhs => arg 5; rw [hj]
      rw [walk_reg h0, ← hj]
    rw [wv] at eqv
    have q12 : τ1 12 = ((2 : ℕ) : ℤ) := by
      rw [p1 12 (by omega) (by omega) (by omega) (by omega)]; exact t12
    have q10 : τ1 10 = ((1 : ℕ) : ℤ) := by
      rw [p1 10 (by omega) (by omega) (by omega) (by omega)]; exact t10
    refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
    · rw [q80, q12] at h2
      have d2 : T.dist v ≤ 2 := by exact_mod_cast h2
      rw [if_pos d2] at eqv
      refine r_const (by simp; omega) ?_
      set τ2 := update τ1 73 1 with hτ2
      have p2 : ∀ a, a ≠ 73 → τ2 a = τ1 a := fun a ha => by rw [hτ2, update_of_ne ha]
      have q73' : τ2 73 = 1 := by rw [hτ2, update_self]
      clear_value τ2
      refine ⟨0, Or.inr ⟨rfl, q73', by rw [p2 71 (by omega)]; exact q71, ?_, ?_, ?_, ?_,
        by rw [p2 10 (by omega), q10]; rfl, ?_⟩, by omega⟩
      · rw [p2 72 (by omega), q72, ← eqv]; simp
      · rw [p2 61 (by omega), q61, ← eqv]; simp
      · rw [← eqv]
        exact ws1.frame (fun a a1 a2 => p2 a (by omega))
      · rw [← eqv]
        exact zs1.frame (fun a a1 a2 => p2 a (by omega))
      · intro a a1 a2 a3 a4
        rw [p2 a (by omega)]; exact fr1 a a1 a2 a3 a4
    · rw [q80, q12] at h2
      have d2 : ¬ T.dist v ≤ 2 := fun c => h2 (by exact_mod_cast c)
      rw [if_neg d2] at eqv
      refine r_copy ?_
      rw [q78]
      set τ2 := update τ1 70 (T.ez j : ℤ) with hτ2
      have p2 : ∀ a, a ≠ 70 → τ2 a = τ1 a := fun a ha => by rw [hτ2, update_of_ne ha]
      have q70' : τ2 70 = (T.ez j : ℤ) := by rw [hτ2, update_self]
      clear_value τ2
      rcases snd with ⟨c, _⟩ | ⟨_, zm, dz, _⟩
      · rw [← hj] at c; omega
      rw [← hj] at dz
      have dz' : T.dist v - 1 = T.dist (T.ez j) := by omega
      rw [dz'] at eqv
      refine ⟨30 * T.dist (T.ez j), Or.inl ⟨T.ez j, acc ++ [(T.ew j, T.ez j)],
        ⟨zm, by rw [List.append_assoc]; exact eqv, by simp; omega, q70',
          by rw [p2 71 (by omega)]; exact q71,
          by rw [p2 61 (by omega), q61]; simp,
          by rw [p2 72 (by omega), q72]; simp,
          by rw [p2 73 (by omega)]; exact q73,
          ws1.frame (fun a a1 a2 => p2 a (by omega)),
          zs1.frame (fun a a1 a2 => p2 a (by omega)),
          fun a a1 a2 a3 a4 => by rw [p2 a (by omega)]; exact fr1 a a1 a2 a3 a4⟩, rfl⟩, by omega⟩
  · -- a node
    rw [t13, w.r70] at hc
    have nv : v < D.n := by
      have : ¬ D.n ≤ v := fun c => hc (by exact_mod_cast c)
      omega
    obtain ⟨_, dn, _, om, dd⟩ := cert.snd_node v nv w.mem
    obtain ⟨c, hcdef⟩ : ∃ c, T.down v = c := ⟨_, rfl⟩
    rw [hcdef] at dn om dd
    have cdown : τ (H + 10 * D.n + v) = (c : ℤ) := by
      rw [arr _ (by omega) (by omega), ← hcdef]; exact p.down v nv
    have creg : τ (H + D.n + c) = (reg c : ℤ) := by
      rw [arr _ (by omega) (by omega)]; exact p.regA c dn
    have rle := g.regle c
    unfold walkNode
    refine r_seq (r_addN (H + 10 * D.n) v (by rw [low 30 (by omega)]; exact cc.r30) w.r70
      (by omega) ?_)
    refine r_seq (r_loadN (H + 10 * D.n + v) (c : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, cdown]) ?_)
    refine r_seq (r_addN (H + D.n) c (by simp (disch := omega) only [update_of_ne, low, cc.r21])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + D.n + c) (reg c : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, creg]) ?_)
    set τ1 := update (update (update (update τ 74 ((H + 10 * D.n + v : ℕ) : ℤ)) 74 (c : ℤ)) 75
      ((H + D.n + c : ℕ) : ℤ)) 75 (reg c : ℤ) with hτ1
    have p1 : ∀ a, a ≠ 74 → a ≠ 75 → τ1 a = τ a := fun a a1 a2 => by
      rw [hτ1, update_of_ne a2, update_of_ne a2, update_of_ne a1, update_of_ne a1]
    have q74 : τ1 74 = (c : ℤ) := by rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q75 : τ1 75 = (reg c : ℤ) := by rw [hτ1, update_self]
    clear_value τ1
    -- the new object
    have fin : ∀ τ2 : Regs, τ2 70 = (obj D.n reg c : ℤ) → (∀ a, a ≠ 70 → τ2 a = τ1 a) →
        WState D reg T ord H s o σ0 (obj D.n reg c) acc τ2 := by
      intro τ2 h70 p2
      have both : ∀ a, a ≠ 70 → a ≠ 74 → a ≠ 75 → τ2 a = τ a := fun a a1 a2 a3 => by
        rw [p2 a a1, p1 a a2 a3]
      refine ⟨om, ?_, by omega, h70,
        by rw [both 71 (by omega) (by omega) (by omega)]; exact w.r71,
        by rw [both 61 (by omega) (by omega) (by omega)]; exact w.r61,
        by rw [both 72 (by omega) (by omega) (by omega)]; exact w.r72,
        by rw [both 73 (by omega) (by omega) (by omega)]; exact w.r73,
        w.ws.frame (fun a a1 a2 => both a (by omega) (by omega) (by omega)),
        w.zs.frame (fun a a1 a2 => both a (by omega) (by omega) (by omega)),
        fun a a1 a2 a3 a4 => by
          rw [both a (by omega) (by omega) (by omega)]; exact w.fr a a1 a2 a3 a4⟩
      rw [← w.eq, walk_node (f := T.dist v) nv (by omega), hcdef,
        show T.dist v - 1 = T.dist (obj D.n reg c) by omega]
    have q11 : τ1 11 = ((0 : ℕ) : ℤ) := by rw [p1 11 (by omega) (by omega)]; exact t11
    refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
    · rw [q75, q11] at h2
      have rc : reg c = 0 := by
        have : reg c ≤ 0 := by exact_mod_cast h2
        omega
      refine r_copy ?_
      have eo : obj D.n reg c = c := by rw [obj, if_pos rc]
      refine ⟨30 * T.dist (obj D.n reg c), Or.inl ⟨_, acc, fin _ ?_ ?_, rfl⟩, by omega⟩
      · rw [update_self, q74, eo]
      · intro a ha; rw [update_of_ne ha]
    · rw [q75, q11] at h2
      have rc : reg c ≠ 0 := fun e => h2 (by rw [e])
      have eo : obj D.n reg c = D.n + reg c - 1 := by rw [obj, if_neg rc]
      refine r_seq (r_addN D.n (reg c) (by rw [p1 13 (by omega) (by omega)]; exact t13) q75
        (by omega) ?_)
      refine r_subN (D.n + reg c) 1 (by rw [update_self])
        (by simp (disch := omega) only [update_of_ne, p1, t10]) (by omega) (by omega) ?_
      refine ⟨30 * T.dist (obj D.n reg c), Or.inl ⟨_, acc, fin _ ?_ ?_, rfl⟩, by omega⟩
      · rw [update_self, eo]
      · intro a ha; rw [update_of_ne ha, update_of_ne ha]

theorem copy_spec (L : ELay D H O V) {σ : Regs} {s : ℕ} {l : List ℕ}
    (h10 : σ 10 = ((1 : ℕ) : ℤ)) (h33 : σ 33 = ((H + 15 * D.n : ℕ) : ℤ))
    (h61 : σ 61 = (s : ℤ)) (h72 : σ 72 = (l.length : ℤ)) (h81 : σ 81 = 0)
    (hS : Seg σ (H + 15 * D.n) l) (hl : l.length ≤ 3 * D.n) (hs : O ≤ s)
    (hsO : s + l.length ≤ O + 36 * D.n + 1) :
    Runs V (.whilelt 81 72 copyTmp) σ (fun t σ' => t ≤ l.length * 7 + 1 ∧ Seg σ' s l ∧
      σ' 61 = ((s + l.length : ℕ) : ℤ) ∧
      (∀ a, a ≠ 61 → a ≠ 81 → a ≠ 82 → (a < s ∨ s + l.length ≤ a) → σ' a = σ a)) := by
  have hH := L.hH
  have hO := L.hO
  have hV := L.hV
  refine r_count (N := l.length) (c := 5) (fun i τ => Seg τ s (l.take i) ∧
      τ 61 = ((s + i : ℕ) : ℤ) ∧
      (∀ a, a ≠ 61 → a ≠ 81 → a ≠ 82 → (a < s ∨ s + i ≤ a) → τ a = σ a))
    ⟨fun i hi => absurd hi (by simp), by simpa using h61, fun _ _ _ _ _ => rfl⟩ h81 h72 ?_ ?_
  swap
  · rintro k σ' hk ⟨h1, h2, h3⟩ _ _
    rw [List.take_length] at h1
    exact ⟨hk, h1, h2, h3⟩
  rintro i hi τ ⟨h1, h2, h3⟩ t81 t72
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by
    rw [h3 10 (by omega) (by omega) (by omega) (by omega)]; exact h10
  have t33 : τ 33 = ((H + 15 * D.n : ℕ) : ℤ) := by
    rw [h3 33 (by omega) (by omega) (by omega) (by omega)]; exact h33
  have cell : τ (H + 15 * D.n + i) = (l[i] : ℤ) := by
    rw [h3 _ (by omega) (by omega) (by omega) (by omega)]; exact hS i hi
  unfold copyTmp
  refine r_seq (r_addN (H + 15 * D.n) i t33 t81 (by omega) ?_)
  refine r_seq (r_loadN (H + 15 * D.n + i) (l[i] : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, cell]) ?_)
  refine r_seq (r_storeN (s + i) (l[i] : ℤ) (by simp (disch := omega) only [update_of_ne, h2])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_seq (r_addN (s + i) 1 (by simp (disch := omega) only [update_of_ne, h2])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_addN i 1 (by simp (disch := omega) only [update_of_ne, t81])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_
  set τ1 := update (update (update (update (update τ 82 ((H + 15 * D.n + i : ℕ) : ℤ)) 82
    (l[i] : ℤ)) (s + i) (l[i] : ℤ)) 61 ((s + i + 1 : ℕ) : ℤ)) 81 ((i + 1 : ℕ) : ℤ) with hτ1
  have p1 : ∀ a, a ≠ 61 → a ≠ 81 → a ≠ 82 → a ≠ s + i → τ1 a = τ a := fun a a1 a2 a3 a4 => by
    rw [hτ1, update_of_ne a2, update_of_ne a1, update_of_ne a4, update_of_ne a3, update_of_ne a3]
  have q61 : τ1 61 = ((s + (i + 1) : ℕ) : ℤ) := by
    rw [hτ1, update_of_ne (by omega), update_self]; congr 1
  have q81 : τ1 81 = ((i + 1 : ℕ) : ℤ) := by rw [hτ1, update_self]
  have qc : τ1 (s + i) = (l[i] : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  clear_value τ1
  refine ⟨le_rfl, ⟨?_, q61, ?_⟩, q81,
    by rw [p1 72 (by omega) (by omega) (by omega) (by omega)]; exact t72⟩
  · intro m hm
    rw [List.length_take] at hm
    rw [List.getElem_take]
    by_cases c : m < i
    · have := h1 m (by rw [List.length_take]; omega)
      rw [List.getElem_take] at this
      rw [p1 _ (by omega) (by omega) (by omega) (by omega)]
      exact this
    · have : m = i := by omega
      subst this
      exact qc
  · intro a a1 a2 a3 a4
    rw [p1 a a1 a2 a3 (by omega)]
    exact h3 a a1 a2 a3 (by omega)

theorem chainCode_length (c : List (ℕ × ℕ)) : (chainCode c).length = 1 + 2 * c.length := by
  simp [chainCode]; omega

theorem emitChain_spec (g : Good D reg pc) (L : ELay D H O V) {σ0 σ : Regs}
    (p : EPre D reg ent T ord H O σ0) (cert : Cert D reg pc T ord) {s o cnt : ℕ}
    (low : ∀ a, a < 60 → σ a = σ0 a)
    (arr : ∀ a, H ≤ a → a < H + 15 * D.n → σ a = σ0 a)
    (hs : O ≤ s) (hsO : s + 1 + 2 * T.dist o ≤ O + 36 * D.n + 1) (ho : o ∈ ord)
    (h65 : σ 65 = (o : ℤ)) (h61 : σ 61 = (s : ℤ)) (h60 : σ 60 = (cnt : ℤ))
    (hcnt : cnt ≤ 2 * D.n) :
    Runs V emitChain σ (fun t σ' => t ≤ 50 * T.dist o + 20 ∧
      Seg σ' s (chainCode (chainOf D reg T o)) ∧
      σ' 61 = ((s + (chainCode (chainOf D reg T o)).length : ℕ) : ℤ) ∧
      σ' 60 = ((cnt + 1 : ℕ) : ℤ) ∧
      (∀ a, a ≠ 60 → a ≠ 61 → (a < 70 ∨ 83 ≤ a) → (a < H + 15 * D.n ∨ H + 18 * D.n ≤ a) →
        (a < s ∨ O + 36 * D.n + 1 ≤ a) → σ' a = σ a)) := by
  have hH := L.hH
  have hO := L.hO
  have hV := L.hV
  have hq := g.qn
  have n1 := g.n1
  have cc := p.c
  have olt := cert.lt o ho
  have olen : T.dist o ≤ 2 * D.n + 1 := by
    have a := cert.dle o ho
    have b := nodup_length_le cert.nodup cert.lt
    omega
  have two := cert.two o ho
  have clen : (chainOf D reg T o).length ≤ T.dist o := walk_length _ _ _ _ _
  have t10 : σ 10 = ((1 : ℕ) : ℤ) := by rw [low 10 (by omega)]; exact cc.r10
  have code := chainCode_length (chainOf D reg T o)
  unfold emitChain
  refine r_seq (r_copy ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_addN s 1 (by simp (disch := omega) only [update_of_ne, h61])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  set σ1 := update (update (update (update (update σ 70 (σ 65)) 71 (update σ 70 (σ 65) 61)) 61
    ((s + 1 : ℕ) : ℤ)) 72 ((0 : ℕ) : ℤ)) 73 ((0 : ℕ) : ℤ) with hσ1
  have p1 : ∀ a, a ≠ 61 → a ≠ 70 → a ≠ 71 → a ≠ 72 → a ≠ 73 → σ1 a = σ a :=
    fun a a1 a2 a3 a4 a5 => by
      rw [hσ1, update_of_ne a5, update_of_ne a4, update_of_ne a1, update_of_ne a3, update_of_ne a2]
  have q70 : σ1 70 = (o : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]; exact h65
  have q71 : σ1 71 = (s : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]; exact h61
  have q61 : σ1 61 = ((s + 1 : ℕ) : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q72 : σ1 72 = ((0 : ℕ) : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q73 : σ1 73 = 0 := by rw [hσ1, update_self]; rfl
  clear_value σ1
  have p' : EPre D reg ent T ord H O σ1 := by
    have a1 : ∀ a, a < 60 → σ1 a = σ0 a := fun a ha => by
      rw [p1 a (by omega) (by omega) (by omega) (by omega) (by omega), low a ha]
    have a2 : ∀ a, H ≤ a → a < H + 15 * D.n → σ1 a = σ0 a := fun a h1 h2 => by
      rw [p1 a (by omega) (by omega) (by omega) (by omega) (by omega), arr a h1 h2]
    have c := p.c
    refine ⟨c.frame (fun a ha => a1 a (by omega)),
      p.regA.frame (fun a h1 h2 => a2 a (by omega) (by omega)),
      p.entA.frame (fun a h1 h2 => a2 a (by omega) (by omega)), p.ent01,
      p.dist.frame (fun a h1 h2 => a2 a (by omega) (by omega)),
      p.down.frame (fun a h1 h2 => a2 a (by omega) (by omega)),
      p.ew.frame (fun a h1 h2 => a2 a (by omega) (by omega)),
      p.ez.frame (fun a h1 h2 => a2 a (by omega) (by omega)),
      fun i hi => ?_, by rw [a1 37 (by omega)]; exact p.r37⟩
    have := nodup_length_le cert.nodup cert.lt
    rw [a2 _ (by omega) (by omega)]; exact p.q i hi
  refine r_seq (r_mono (walkLoop_spec (s := s) (o := o) (v := o) (acc := []) g L p' cert hs hsO ho
    ⟨ho, by simp [chainOf], by simp, q70, q71, by simpa using q61, by simpa using q72, q73,
      fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp),
      fun _ _ _ _ _ => rfl⟩) ?_)
  rintro k τ ⟨hk, u71, u72, u61, uws, uzs, ufr⟩
  have fr2 : ∀ a, a ≠ 61 → (a < 70 ∨ 81 ≤ a) → (a < H + 15 * D.n ∨ H + 18 * D.n ≤ a) →
      (a < s + 1 ∨ s + 1 + T.dist o ≤ a) → τ a = σ a := by
    intro a a1 a2 a3 a4
    rw [ufr a a1 a2 a3 a4, p1 a a1 (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨c, hc⟩ : ∃ c, chainOf D reg T o = c := ⟨_, rfl⟩
  rw [hc] at u72 u61 uws uzs clen code ⊢
  refine r_seq (r_storeN s (c.length : ℤ) u71 u72 ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  set τ1 := update (update τ s (c.length : ℤ)) 81 ((0 : ℕ) : ℤ) with hτ1
  have r1 : ∀ a, a ≠ 81 → a ≠ s → τ1 a = τ a := fun a a1 a2 => by
    rw [hτ1, update_of_ne a1, update_of_ne a2]
  have rs : τ1 s = (c.length : ℤ) := by rw [hτ1, update_of_ne (by omega), update_self]
  have r81 : τ1 81 = 0 := by rw [hτ1, update_self]; rfl
  clear_value τ1
  have zlen : (c.map Prod.snd).length = c.length := List.length_map _
  refine r_seq (r_mono (copy_spec L (s := s + 1 + c.length) (l := c.map Prod.snd)
    (by rw [r1 10 (by omega) (by omega), fr2 10 (by omega) (by omega) (by omega) (by omega)]
        exact t10)
    (by rw [r1 33 (by omega) (by omega), fr2 33 (by omega) (by omega) (by omega) (by omega),
          low 33 (by omega)]
        exact cc.r33)
    (by rw [r1 61 (by omega) (by omega)]; exact u61)
    (by rw [r1 72 (by omega) (by omega), zlen]; exact u72) r81
    (uzs.frame (fun a a1 a2 => r1 a (by omega) (by omega)))
    (by omega) (by omega) (by omega)) ?_)
  rintro k2 τ2 ⟨hk2, wseg, w61, wfr⟩
  rw [zlen] at hk2 w61 wfr
  have x60 : τ2 60 = (cnt : ℤ) := by
    rw [wfr 60 (by omega) (by omega) (by omega) (by omega), r1 60 (by omega) (by omega),
      ufr 60 (by omega) (by omega) (by omega) (by omega),
      p1 60 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h60
  have x10 : τ2 10 = ((1 : ℕ) : ℤ) := by
    rw [wfr 10 (by omega) (by omega) (by omega) (by omega), r1 10 (by omega) (by omega),
      fr2 10 (by omega) (by omega) (by omega) (by omega)]
    exact t10
  refine r_addN cnt 1 x60 x10 (by omega) ?_
  set τ3 := update τ2 60 ((cnt + 1 : ℕ) : ℤ) with hτ3
  have r3 : ∀ a, a ≠ 60 → τ3 a = τ2 a := fun a ha => by rw [hτ3, update_of_ne ha]
  have t60 : τ3 60 = ((cnt + 1 : ℕ) : ℤ) := by rw [hτ3, update_self]
  clear_value τ3
  have all : ∀ a, a ≠ 60 → a ≠ 61 → (a < 70 ∨ 83 ≤ a) → (a < H + 15 * D.n ∨ H + 18 * D.n ≤ a) →
      (a < s ∨ s + (chainCode c).length ≤ a) →
      (a < s + 1 ∨ s + 1 + T.dist o ≤ a) → τ3 a = σ a := by
    intro a a1 a2 a3 a4 a5 a6
    rw [r3 a a1, wfr a a2 (by omega) (by omega) (by omega), r1 a (by omega) (by omega)]
    exact fr2 a a2 (by omega) a4 a6
  refine ⟨by omega, ?_, ?_, t60, ?_⟩
  · intro i hi
    have e : chainCode c = c.length :: c.map Prod.fst ++ c.map Prod.snd := rfl
    simp only [e]
    rw [r3 _ (by omega)]
    rcases i with _ | i
    · rw [Nat.add_zero, wfr s (by omega) (by omega) (by omega) (by omega)]
      simpa using rs
    · by_cases c1 : i < c.length
      · rw [wfr _ (by omega) (by omega) (by omega) (by omega), r1 _ (by omega) (by omega)]
        simp only [List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simpa using c1), show s + (i + 1) = s + 1 + i by omega]
        exact uws i (by simpa using c1)
      · have i2 : i - c.length < (c.map Prod.snd).length := by
          rw [zlen]; omega
        have := wseg (i - c.length) i2
        simp only [List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp; omega),
          show s + (i + 1) = s + 1 + c.length + (i - c.length) by omega]
        first
          | exact Nat.lt_of_succ_le (by simpa [-Nat.add_one_le_iff] using this)
          | simpa using this
  · rw [r3 _ (by omega), w61]; congr 1; omega
  · intro a a1 a2 a3 a4 a5
    exact all a a1 a2 a3 a4 (by omega) (by omega)

theorem flat_snoc (l : List ℕ) (o : ℕ) :
    flat D reg T (l ++ [o]) = flat D reg T l ++ chainCode (chainOf D reg T o) := by
  simp [flat]

theorem flat_length (l : List ℕ) (h : ∀ o ∈ l, 2 ≤ T.dist o) :
    (flat D reg T l).length ≤ 3 * (l.map T.dist).sum := by
  induction l with
  | nil => simp [flat]
  | cons a t ih =>
    have a2 := h a (by simp)
    have := ih (fun o ho => h o (List.mem_cons_of_mem _ ho))
    have c : (chainOf D reg T a).length ≤ T.dist a := walk_length _ _ _ _ _
    unfold flat at *
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, chainCode_length]
    omega

theorem entries_snoc (n : ℕ) (ent : ℕ → ℕ) (l : List ℕ) (o : ℕ) :
    entries n ent (l ++ [o]) = entries n ent l ++
      (if n ≤ o ∧ ent (o - n) = 1 then [o] else []) := by
  unfold entries
  rw [List.filter_append]
  by_cases h : n ≤ o ∧ ent (o - n) = 1 <;> simp [h]

structure OState (D : Data) (reg ent : ℕ → ℕ) (T : Tab) (ord : List ℕ) (H O : ℕ) (σ0 : Regs)
    (i : ℕ) (σ : Regs) : Prop where
  r60 : σ 60 = ((sel (12 * D.n) T.dist 0 (entries D.n ent (ord.take i))).length : ℤ)
  r61 : σ 61 = ((O + 1 + (flat D reg T
    (sel (12 * D.n) T.dist 0 (entries D.n ent (ord.take i)))).length : ℕ) : ℤ)
  r62 : σ 62 = (((entries D.n ent (ord.take i)).map T.dist).sum : ℤ)
  r63 : σ 63 = (i : ℤ)
  seg : Seg σ (O + 1) (flat D reg T (sel (12 * D.n) T.dist 0 (entries D.n ent (ord.take i))))
  fr : EFr D H O σ0 σ

theorem _root_.MinDegST.Chains.chk_emit_spec (g : Good D reg pc) (L : ELay D H O V) {σ : Regs}
    (p : EPre D reg ent T ord H O σ) (cert : Cert D reg pc T ord)
    (h90 : σ 90 = (ord.length : ℤ)) :
    Runs V emit σ (fun t σ' => t ≤ 1100 * D.n + 20 ∧
      σ' O = ((sel (12 * D.n) T.dist 0 (entries D.n ent ord)).length : ℤ) ∧
      Seg σ' (O + 1) (flat D reg T (sel (12 * D.n) T.dist 0 (entries D.n ent ord))) ∧
      σ' 61 = ((O + 1 + (flat D reg T
        (sel (12 * D.n) T.dist 0 (entries D.n ent ord))).length : ℕ) : ℤ) ∧
      (flat D reg T (sel (12 * D.n) T.dist 0 (entries D.n ent ord))).length ≤ 36 * D.n ∧
      (sel (12 * D.n) T.dist 0 (entries D.n ent ord)).length ≤ 2 * D.n ∧
      EFr D H O σ σ') := by
  have hH := L.hH
  have hO := L.hO
  have hV := L.hV
  have hV2 := L.hV2
  have hq := g.qn
  have n1 := g.n1
  have cc := p.c
  have olen : ord.length ≤ 2 * D.n := by
    have := nodup_length_le cert.nodup cert.lt
    omega
  -- bounds on any prefix of the queue
  have bnd : ∀ i, let S := sel (12 * D.n) T.dist 0 (entries D.n ent (ord.take i))
      (S.map T.dist).sum ≤ 12 * D.n ∧ (flat D reg T S).length ≤ 3 * (S.map T.dist).sum ∧
      S.length ≤ i ∧ S.length ≤ 2 * D.n := by
    intro i S
    have sub : S.Sublist (ord.take i) :=
      (sel_sublist _ _ _ _).trans List.filter_sublist
    have sub2 : S.Sublist ord := sub.trans (List.take_sublist _ _)
    refine ⟨le_trans (sel_sum _ _ _ _) (by omega), flat_length _ (fun o ho => ?_),
      le_trans sub.length_le (List.length_take_le _ _), le_trans sub2.length_le olen⟩
    exact cert.two o (sub2.subset ho)
  have dsum : ∀ i, ((entries D.n ent (ord.take i)).map T.dist).sum ≤ 2 * D.n * (2 * D.n + 1) := by
    intro i
    have sub : (entries D.n ent (ord.take i)).Sublist ord :=
      List.filter_sublist.trans (List.take_sublist _ _)
    have := List.sum_le_card_nsmul ((entries D.n ent (ord.take i)).map T.dist) (2 * D.n + 1) (by
      intro x hx
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      have := cert.dle o (sub.subset ho)
      omega)
    rw [List.length_map, smul_eq_mul] at this
    exact le_trans this (Nat.mul_le_mul_right _ (le_trans sub.length_le olen))
  have sq : 2 * D.n * (2 * D.n + 1) ≤ V := by
    have : 2 * D.n * (2 * D.n + 1) ≤ 8 * D.n * D.n + 40 * D.n := by nlinarith
    omega
  unfold emit
  refine r_seq (r_constN 0 (by omega) ?_)
  refine r_seq (r_addN O 1 (by simp (disch := omega) only [update_of_ne, p.r37])
    (by simp (disch := omega) only [update_of_ne, cc.r10]) (by omega) ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  set σ1 := update (update (update (update σ 60 ((0 : ℕ) : ℤ)) 61 ((O + 1 : ℕ) : ℤ)) 62
    ((0 : ℕ) : ℤ)) 63 ((0 : ℕ) : ℤ) with hσ1
  have p1 : ∀ a, a ≠ 60 → a ≠ 61 → a ≠ 62 → a ≠ 63 → σ1 a = σ a := fun a a1 a2 a3 a4 => by
    rw [hσ1, update_of_ne a4, update_of_ne a3, update_of_ne a2, update_of_ne a1]
  have o0 : OState D reg ent T ord H O σ 0 σ1 := by
    have e0 : sel (12 * D.n) T.dist 0 (entries D.n ent (ord.take 0)) = [] := by
      simp [entries, sel]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun a a1 _ _ => p1 a (by omega) (by omega) (by omega) (by omega)⟩
    · rw [e0, hσ1]; simp (disch := omega) only [update_of_ne, update_self]; rfl
    · rw [e0, hσ1]; simp (disch := omega) only [update_of_ne, update_self]; rfl
    · rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]; simp [entries]
    · rw [hσ1, update_self]
    · rw [e0]; intro i hi; simp [flat] at hi
  clear_value σ1
  refine r_seq (r_mono (r_whileP (Q := fun k σ' => k ≤ 1060 * D.n + 1 ∧
      OState D reg ent T ord H O σ ord.length σ')
    (fun P τ => ∃ i ≤ ord.length, OState D reg ent T ord H O σ i τ ∧
      P = 50 * (2 * D.n - i) + 80 * (12 * D.n -
        ((sel (12 * D.n) T.dist 0 (entries D.n ent (ord.take i))).map T.dist).sum))
    (50 * (2 * D.n) + 80 * (12 * D.n))
    ⟨0, Nat.zero_le _, o0, by simp [entries, sel]⟩ ?_ ?_) ?_)
  rotate_left
  · rintro k P τ ⟨i, hi, st, rfl⟩ hnlt hk
    have t90 : τ 90 = (ord.length : ℤ) := by
      rw [st.fr 90 (by omega) (by omega) (by omega)]; exact h90
    have : i = ord.length := by
      rw [st.r63, t90] at hnlt
      have : ¬ i < ord.length := by exact_mod_cast hnlt
      omega
    subst this
    exact ⟨by omega, st⟩
  · rintro k τ ⟨hk, st⟩
    have b := bnd ord.length
    have t37 : τ 37 = (O : ℤ) := by rw [st.fr 37 (by omega) (by omega) (by omega)]; exact p.r37
    have st60 := st.r60
    have sg := st.seg
    have s61 := st.r61
    simp only [List.take_length] at b st60 sg s61
    refine r_storeN O _ t37 st60 ?_
    refine ⟨by omega, by rw [update_self], sg.frame (fun a a1 a2 => update_of_ne (by omega) _ _),
      by rw [update_of_ne (by omega)]; exact s61, by omega, b.2.2.2, ?_⟩
    intro a a1 a2 a3
    rw [update_of_ne (by omega)]
    exact st.fr a a1 a2 a3
  rintro P τ ⟨i, hi, st, rfl⟩ hlt
  have t90 : τ 90 = (ord.length : ℤ) := by
    rw [st.fr 90 (by omega) (by omega) (by omega)]; exact h90
  have il : i < ord.length := by
    rw [st.r63, t90] at hlt; exact_mod_cast hlt
  obtain ⟨o, ho⟩ : ∃ o, ord[i] = o := ⟨_, rfl⟩
  have omem : o ∈ ord := ho ▸ List.getElem_mem il
  have olt := cert.lt o omem
  have two := cert.two o omem
  have dle := cert.dle o omem
  have b := bnd i
  simp only at b
  obtain ⟨E, hE⟩ : ∃ E, E = entries D.n ent (ord.take i) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = sel (12 * D.n) T.dist 0 E := ⟨_, rfl⟩
  have r60 := st.r60
  have r61 := st.r61
  have r62 := st.r62
  have seg := st.seg
  rw [← hE] at r60 r61 r62 seg b ⊢
  rw [← hS] at r60 r61 seg b ⊢
  have etake : entries D.n ent (ord.take (i + 1)) = E ++
      (if D.n ≤ o ∧ ent (o - D.n) = 1 then [o] else []) := by
    rw [List.take_succ_eq_append_getElem il, ho, entries_snoc, hE]
  have low : ∀ a, a < 60 → τ a = σ a := fun a ha => st.fr a (by omega) (by omega) (by omega)
  have arr : ∀ a, H ≤ a → a < H + 15 * D.n → τ a = σ a := fun a a1 a2 =>
    st.fr a (by omega) (by omega) (by omega)
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by rw [low 10 (by omega)]; exact cc.r10
  have t13 : τ 13 = (D.n : ℤ) := by rw [low 13 (by omega)]; exact cc.r13
  have qc : τ (H + 13 * D.n + i) = (o : ℤ) := by
    rw [arr _ (by omega) (by omega), p.q i il, ho]
  unfold emitBody
  refine r_seq (r_addN (H + 13 * D.n) i (by rw [low 32 (by omega)]; exact cc.r32) st.r63
    (by omega) ?_)
  refine r_seq (r_loadN (H + 13 * D.n + i) (o : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, qc]) ?_)
  set τ1 := update (update τ 64 ((H + 13 * D.n + i : ℕ) : ℤ)) 65 (o : ℤ) with hτ1
  have q1 : ∀ a, a ≠ 64 → a ≠ 65 → τ1 a = τ a := fun a a1 a2 => by
    rw [hτ1, update_of_ne a2, update_of_ne a1]
  have q65 : τ1 65 = (o : ℤ) := by rw [hτ1, update_self]
  clear_value τ1
  -- the conditional
  have cond : Runs V (.ifle 13 65
      (.seq (.sub 66 65 13) <| .seq (.add 67 24 66) <| .seq (.load 67 67) <|
        .ifle 10 67 emitEntry .skip) .skip) τ1 (fun t σ' =>
      let E' := E ++ (if D.n ≤ o ∧ ent (o - D.n) = 1 then [o] else [])
      let S' := sel (12 * D.n) T.dist 0 E'
      t + 80 * (12 * D.n - (S'.map T.dist).sum) ≤ 20 + 80 * (12 * D.n - (S.map T.dist).sum) ∧
      σ' 60 = (S'.length : ℤ) ∧ σ' 61 = ((O + 1 + (flat D reg T S').length : ℕ) : ℤ) ∧
      σ' 62 = ((E'.map T.dist).sum : ℤ) ∧ Seg σ' (O + 1) (flat D reg T S') ∧
      σ' 63 = (i : ℤ) ∧ EFr D H O σ σ') := by
    -- nothing selected, registers `64 … 68` and `62` changed
    have nothing : ∀ (τ2 : Regs) (E' : List ℕ), (∀ a, a ≠ 62 → (a < 64 ∨ 69 ≤ a) → τ2 a = τ a) →
        sel (12 * D.n) T.dist 0 E' = S → τ2 62 = ((E'.map T.dist).sum : ℤ) →
        τ2 60 = ((sel (12 * D.n) T.dist 0 E').length : ℤ) ∧
        τ2 61 = ((O + 1 + (flat D reg T (sel (12 * D.n) T.dist 0 E')).length : ℕ) : ℤ) ∧
        τ2 62 = ((E'.map T.dist).sum : ℤ) ∧ Seg τ2 (O + 1) (flat D reg T
          (sel (12 * D.n) T.dist 0 E')) ∧ τ2 63 = (i : ℤ) ∧ EFr D H O σ τ2 := by
      intro τ2 E' e eS e62
      have flen : (flat D reg T S).length ≤ 36 * D.n := by omega
      rw [eS]
      refine ⟨by rw [e 60 (by omega) (by omega)]; exact r60,
        by rw [e 61 (by omega) (by omega)]; exact r61, e62,
        seg.frame (fun a a1 a2 => e a (by omega) (by omega)),
        by rw [e 63 (by omega) (by omega)]; exact st.r63,
        fun a a1 a2 a3 => by rw [e a (by omega) (by omega)]; exact st.fr a a1 a2 a3⟩
    have r62' : τ 62 = ((E.map T.dist).sum : ℤ) := r62
    refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
    swap
    · rw [q1 13 (by omega) (by omega), t13, q65] at h1
      have no : ¬ D.n ≤ o := fun c => h1 (by exact_mod_cast c)
      have e' : E ++ (if D.n ≤ o ∧ ent (o - D.n) = 1 then [o] else []) = E := by
        rw [if_neg (fun c => no c.1), List.append_nil]
      refine r_skip ?_
      have := nothing τ1 E (fun a _ a2 => q1 a (by omega) (by omega)) hS.symm
        (by rw [q1 62 (by omega) (by omega)]; exact r62')
      simp only [e']
      exact ⟨by rw [← hS]; omega, this⟩
    rw [q1 13 (by omega) (by omega), t13, q65] at h1
    have no : D.n ≤ o := by exact_mod_cast h1
    obtain ⟨j, hj⟩ : ∃ j, o = D.n + j := ⟨o - D.n, by omega⟩
    have jl : j < D.rg.length := by omega
    have ej : o - D.n = j := by omega
    have entc : τ (H + 4 * D.n + j) = (ent j : ℤ) := by
      rw [arr _ (by omega) (by omega)]; exact p.entA j jl
    refine r_seq (r_subN o D.n q65 (by rw [q1 13 (by omega) (by omega)]; exact t13) no (by omega) ?_)
    rw [ej]
    refine r_seq (r_addN (H + 4 * D.n) j
      (by simp (disch := omega) only [update_of_ne, q1, low, cc.r24])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H + 4 * D.n + j) (ent j : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, q1, entc]) ?_)
    set τ2 := update (update (update τ1 66 (j : ℤ)) 67 ((H + 4 * D.n + j : ℕ) : ℤ)) 67 (ent j : ℤ)
      with hτ2
    have q2 : ∀ a, (a < 64 ∨ 69 ≤ a) → τ2 a = τ a := fun a ha => by
      rw [hτ2, update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
        q1 a (by omega) (by omega)]
    have s67 : τ2 67 = (ent j : ℤ) := by rw [hτ2, update_self]
    have s65 : τ2 65 = (o : ℤ) := by
      rw [hτ2, update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]
      exact q65
    clear_value τ2
    have s10 : τ2 10 = ((1 : ℕ) : ℤ) := by rw [q2 10 (by omega)]; exact t10
    refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
    swap
    · have ent0 : ent j ≠ 1 := by
        intro c
        rw [s10, s67, c] at h2
        exact h2 le_rfl
      have e' : E ++ (if D.n ≤ o ∧ ent j = 1 then [o] else []) = E := by
        rw [if_neg (fun c => ent0 c.2), List.append_nil]
      refine r_skip ?_
      have := nothing τ2 E (fun a _ a2 => q2 a a2) hS.symm
        (by rw [q2 62 (by omega)]; exact r62')
      simp only [e']
      exact ⟨by rw [← hS]; omega, this⟩
    have ent1 : ent j = 1 := by
      rw [s10, s67] at h2
      have : 1 ≤ ent j := by exact_mod_cast h2
      rcases p.ent01 j with c | c <;> omega
    have e' : E ++ (if D.n ≤ o ∧ ent j = 1 then [o] else []) = E ++ [o] := by
      rw [if_pos ⟨no, ent1⟩]
    have sum' : ((E ++ [o]).map T.dist).sum = (E.map T.dist).sum + T.dist o := by simp
    have sumb : (E.map T.dist).sum + T.dist o ≤ 2 * D.n * (2 * D.n + 1) := by
      have := dsum (i + 1)
      rw [etake, ej, e', sum'] at this
      exact this
    have dc : τ2 (H + 11 * D.n + o) = (T.dist o : ℤ) := by
      rw [q2 _ (by omega), arr _ (by omega) (by omega)]; exact p.dist o olt
    unfold emitEntry
    refine r_seq (r_addN (H + 11 * D.n) o (by rw [q2 31 (by omega), low 31 (by omega)]; exact cc.r31)
      s65 (by omega) ?_)
    refine r_seq (r_loadN (H + 11 * D.n + o) (T.dist o : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, dc]) ?_)
    refine r_seq (r_addN (E.map T.dist).sum (T.dist o)
      (by simp (disch := omega) only [update_of_ne, q2, r62'])
      (by simp (disch := omega) only [update_self]) (le_trans sumb sq) ?_)
    set τ3 := update (update (update τ2 68 ((H + 11 * D.n + o : ℕ) : ℤ)) 68 (T.dist o : ℤ)) 62
      (((E.map T.dist).sum + T.dist o : ℕ) : ℤ) with hτ3
    have q3 : ∀ a, a ≠ 62 → (a < 64 ∨ 69 ≤ a) → τ3 a = τ a := fun a a1 a2 => by
      rw [hτ3, update_of_ne a1, update_of_ne (by omega), update_of_ne (by omega), q2 a a2]
    have u62 : τ3 62 = (((E.map T.dist).sum + T.dist o : ℕ) : ℤ) := by rw [hτ3, update_self]
    have u65 : τ3 65 = (o : ℤ) := by
      rw [hτ3, update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]
      exact s65
    clear_value τ3
    have u15 : τ3 15 = ((12 * D.n : ℕ) : ℤ) := by
      rw [q3 15 (by omega) (by omega), low 15 (by omega)]; exact cc.r15
    have esel : sel (12 * D.n) T.dist 0 (E ++ [o]) = S ++
        (if (E.map T.dist).sum + T.dist o ≤ 12 * D.n then [o] else []) := by
      rw [sel_snoc, Nat.zero_add, hS]
    refine r_ifle (fun h3 => ?_) (fun h3 => ?_)
    swap
    · rw [u62, u15] at h3
      have big : ¬ (E.map T.dist).sum + T.dist o ≤ 12 * D.n := fun c => h3 (by exact_mod_cast c)
      have eS : sel (12 * D.n) T.dist 0 (E ++ [o]) = S := by
        rw [esel, if_neg big, List.append_nil]
      refine r_skip ?_
      have := nothing τ3 (E ++ [o]) q3 eS (by rw [sum']; exact u62)
      simp only [e']
      exact ⟨by rw [eS]; omega, this⟩
    rw [u62, u15] at h3
    have fits : (E.map T.dist).sum + T.dist o ≤ 12 * D.n := by exact_mod_cast h3
    have eS : sel (12 * D.n) T.dist 0 (E ++ [o]) = S ++ [o] := by rw [esel, if_pos fits]
    have selsum : (S.map T.dist).sum ≤ (E.map T.dist).sum := by
      rw [hS]
      exact List.Sublist.sum_le_sum ((sel_sublist _ _ _ _).map _) (fun _ _ => Nat.zero_le _)
    have flen : (flat D reg T S).length ≤ 3 * (S.map T.dist).sum := b.2.1
    refine r_mono (emitChain_spec (σ0 := σ) (s := O + 1 + (flat D reg T S).length) (o := o)
      (cnt := S.length) g L p cert
      (fun a ha => by rw [q3 a (by omega) (by omega), low a ha])
      (fun a a1 a2 => by rw [q3 a (by omega) (by omega), arr a a1 a2])
      (by omega) (by omega) omem u65
      (by rw [q3 61 (by omega) (by omega)]; exact r61)
      (by rw [q3 60 (by omega) (by omega)]; exact r60) b.2.2.2) ?_
    rintro k σ' ⟨hk, cseg, c61, c60, cfr⟩
    have clen : (chainOf D reg T o).length ≤ T.dist o := walk_length _ _ _ _ _
    have code := chainCode_length (chainOf D reg T o)
    have S' : ((S ++ [o]).map T.dist).sum = (S.map T.dist).sum + T.dist o := by simp
    simp only [e', eS]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [S']; omega
    · rw [c60]; simp
    · rw [c61, flat_snoc, List.length_append]; congr 1; omega
    · rw [cfr 62 (by omega) (by omega) (by omega) (by omega) (by omega), sum']; exact u62
    · rw [flat_snoc]
      intro m hm
      rw [List.length_append] at hm
      by_cases c : m < (flat D reg T S).length
      · rw [List.getElem_append_left c,
          cfr _ (by omega) (by omega) (by omega) (by omega) (by omega),
          q3 _ (by omega) (by omega)]
        exact seg m c
      · have := cseg (m - (flat D reg T S).length) (by omega)
        rw [List.getElem_append_right (by omega),
          show O + 1 + m = O + 1 + (flat D reg T S).length + (m - (flat D reg T S).length) by omega]
        exact this
    · rw [cfr 63 (by omega) (by omega) (by omega) (by omega) (by omega),
        q3 63 (by omega) (by omega)]
      exact st.r63
    · intro a a1 a2 a3
      rw [cfr a (by omega) (by omega) (by omega) a2 (by omega),
        q3 a (by omega) (by omega)]
      exact st.fr a a1 a2 a3
  refine r_seq (r_mono cond ?_)
  rintro k τ4 ⟨hk, c60, c61, c62, cseg, c63, cfr⟩
  have u10 : τ4 10 = ((1 : ℕ) : ℤ) := by
    rw [cfr 10 (by omega) (by omega) (by omega)]; exact cc.r10
  refine r_addN i 1 c63 u10 (by omega) ?_
  have fin : ∀ a, a ≠ 63 → update τ4 63 ((i + 1 : ℕ) : ℤ) a = τ4 a := fun a ha => update_of_ne ha _ _
  simp only [← etake] at hk c60 c61 c62 cseg
  refine ⟨_, ⟨i + 1, il, ⟨by rw [fin 60 (by omega)]; exact c60, by rw [fin 61 (by omega)]; exact c61,
    by rw [fin 62 (by omega)]; exact c62, by rw [update_self],
    cseg.frame (fun a a1 a2 => fin a (by omega)),
    fun a a1 a2 a3 => by rw [fin a (by omega)]; exact cfr a a1 a2 a3⟩, rfl⟩, ?_⟩
  omega

end MinDegST.Enc
end

theorem solution : type_of% @MinDegST.Chains.chk_emit_spec := @MinDegST.Chains.chk_emit_spec
