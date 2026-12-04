-- Prove2me | solution 1 for MinDegST.Chains.scan_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T23:34:53.071548+00:00
-- url     : https://prove2.me/submissions/613c2523-df09-4c44-9ff6-a9db6e378e84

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

theorem nbr_symm (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ nbr es v ↔ v ∈ nbr es w := by
  rw [mem_nbr, mem_nbr, or_comm]

theorem Arr.frame {σ σ' : Regs} {a len : ℕ} {f : ℕ → ℕ} (h : Arr σ a len f)
    (e : ∀ x, a ≤ x → x < a + len → σ' x = σ x) : Arr σ' a len f := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

theorem Arr.update {σ : Regs} {a len : ℕ} {f : ℕ → ℕ} (h : Arr σ a len f) (i v : ℕ) :
    Arr (Function.update σ (a + i) (v : ℤ)) a len (Function.update f i v) := by
  intro j hj
  by_cases e : j = i
  · subst e; rw [update_self, update_self]
  · rw [update_of_ne (by omega), update_of_ne e]; exact h j hj

theorem Seg.get {σ : Regs} {a x p : ℕ} {I pre post : List ℕ} (h : Seg σ a I)
    (e : I = pre ++ x :: post) (hp : p = a + pre.length) : σ p = (x : ℤ) := by
  subst e hp
  rw [h pre.length (by simp)]
  simp

theorem pairs_length (es : List (ℕ × ℕ)) : (pairs es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem pairs_get {σ : Regs} {a : ℕ} {es : List (ℕ × ℕ)} (h : Seg σ a (pairs es)) (i : ℕ)
    (hi : i < es.length) : σ (a + 2 * i) = ((es[i]).1 : ℤ) ∧ σ (a + 2 * i + 1) = ((es[i]).2 : ℤ) := by
  have e : pairs es = pairs (es.take i) ++ (es[i]).1 :: (es[i]).2 :: pairs (es.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i es, List.drop_eq_getElem_cons hi]
    unfold pairs
    rw [List.flatMap_append, List.flatMap_cons]
    rfl
  have l : (pairs (es.take i)).length = 2 * i := by
    rw [pairs_length, List.length_take]; omega
  refine ⟨h.get e (by omega), h.get (pre := pairs (es.take i) ++ [(es[i]).1])
    (post := pairs (es.drop (i + 1))) ?_ (by simp [l]; omega)⟩
  rw [e]; simp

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

theorem BQ.len (g : Good D reg pc) (h : BQ D reg pc H T ord σ) :
    ord.length ≤ D.n + D.rg.length :=
  nodup_length_le h.nodup h.lt

theorem BQ.frame (g : Good D reg pc) (h : BQ D reg pc H T ord σ)
    (e1 : ∀ a, H + 8 * D.n ≤ a → a < H + 15 * D.n → σ' a = σ a) (e2 : σ' 90 = σ 90) :
    BQ D reg pc H T ord σ' := by
  have hlen := h.len g
  have hq := g.qn
  exact ⟨h.nodup, h.lt, h.mem, h.sorted, h.dle, h.two, h.snd_reg, h.snd_node,
    h.dist.frame (fun a h1 h2 => e1 a (by omega) (by omega)),
    h.down.frame (fun a h1 h2 => e1 a (by omega) (by omega)),
    h.ew.frame (fun a h1 h2 => e1 a (by omega) (by omega)),
    h.ez.frame (fun a h1 h2 => e1 a (by omega) (by omega)),
    fun i hi => by rw [e1 _ (by omega) (by omega)]; exact h.q i hi, by rw [e2]; exact h.r90⟩

theorem BQ.fresh (h : BQ D reg pc H T ord σ) {o : ℕ} (ho : o < D.n + D.rg.length)
    (h0 : T.dist o = 0) : o ∉ ord := fun hm => (h.mem o ho).1 hm h0

theorem sorted_snoc {f f' : ℕ → ℕ} {l : List ℕ} {o d : ℕ}
    (h : l.Pairwise (fun a b => f a ≤ f b)) (e : ∀ a ∈ l, f' a = f a) (eo : f' o = d)
    (hd : ∀ a ∈ l, f a ≤ d) : (l ++ [o]).Pairwise (fun a b => f' a ≤ f' b) := by
  rw [List.pairwise_append]
  refine ⟨h.imp_of_mem (fun ha hb hab => by rw [e _ ha, e _ hb]; exact hab), by simp, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  rw [hb, eo, e a ha]
  exact hd a ha

/-- Discover the region `j`. -/
theorem BQ.pushReg (g : Good D reg pc) (h : BQ D reg pc H T ord σ) {j d w z : ℕ}
    (hj : j < D.rg.length) (h0 : T.dist (D.n + j) = 0) (hd2 : 2 ≤ d) (hdl : d ≤ ord.length + 2)
    (hmax : ∀ o ∈ ord, T.dist o ≤ d) (hw : w ∈ D.rg[j]) (hz : z ∈ nbr D.es w)
    (hwit : (d = 2 ∧ Term D reg w z) ∨ (reg z = 0 ∧ z ∈ ord ∧ d = T.dist z + 1 ∧ 3 ≤ d))
    (e1 : ∀ a, H + 8 * D.n ≤ a → a < H + 15 * D.n → σ' a =
      update (update (update (update σ (H + 11 * D.n + (D.n + j)) (d : ℤ)) (H + 8 * D.n + j) (w : ℤ))
        (H + 9 * D.n + j) (z : ℤ)) (H + 13 * D.n + ord.length) ((D.n + j : ℕ) : ℤ) a)
    (e2 : σ' 90 = ((ord.length + 1 : ℕ) : ℤ)) :
    BQ D reg pc H ⟨update T.dist (D.n + j) d, T.down, update T.ew j w, update T.ez j z⟩
      (ord ++ [D.n + j]) σ' := by
  have hq := g.qn
  have hlen := h.len g
  have nm : D.n + j ∉ ord := h.fresh (by omega) h0
  have nd : (ord ++ [D.n + j]).Nodup := by
    rw [List.nodup_append]
    exact ⟨h.nodup, by simp, fun a ha b hb e => nm (by simp at hb; subst e hb; exact ha)⟩
  have ltn : ∀ o ∈ ord ++ [D.n + j], o < D.n + D.rg.length := by
    intro o ho
    rw [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · exact h.lt o ho
    · omega
  have hlen' := nodup_length_le nd ltn
  rw [List.length_append, List.length_singleton] at hlen'
  have old : ∀ o ∈ ord, update T.dist (D.n + j) d o = T.dist o := fun o ho =>
    update_of_ne (fun e => nm (by rw [← e]; exact ho)) _ _
  have objne : ∀ c < D.n, obj D.n reg c ∈ ord → update T.dist (D.n + j) d (obj D.n reg c)
      = T.dist (obj D.n reg c) := fun c _ ho => old _ ho
  refine ⟨nd, ltn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho
    show _ ↔ update T.dist (D.n + j) d o ≠ 0
    rw [List.mem_append, List.mem_singleton, update_apply]
    split_ifs with e
    · simp [e]; omega
    · rw [h.mem o ho]; simp [e]
  · exact sorted_snoc h.sorted old (update_self _ _ _) hmax
  · intro i hi
    show update T.dist (D.n + j) d _ ≤ _
    by_cases c : i < ord.length
    · rw [List.getElem_append_left c, old _ (List.getElem_mem c)]; exact h.dle i c
    · have ei : i = ord.length := by
        rw [List.length_append, List.length_singleton] at hi; omega
      subst ei
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero, update_self]
      exact hdl
  · intro o ho
    show 2 ≤ update T.dist (D.n + j) d o
    rw [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · rw [old o ho]; exact h.two o ho
    · rw [update_self]; exact hd2
  · intro j' hj' hm
    rw [List.mem_append, List.mem_singleton] at hm
    show update T.ew j w j' ∈ _ ∧ update T.ez j z j' ∈ nbr D.es (update T.ew j w j') ∧
      ((update T.dist (D.n + j) d (D.n + j') = 2 ∧
        Term D reg (update T.ew j w j') (update T.ez j z j')) ∨
       (reg (update T.ez j z j') = 0 ∧ update T.ez j z j' ∈ ord ++ [D.n + j] ∧
        update T.dist (D.n + j) d (D.n + j') =
          update T.dist (D.n + j) d (update T.ez j z j') + 1 ∧
        3 ≤ update T.dist (D.n + j) d (D.n + j')))
    by_cases e : j' = j
    · subst e
      simp only [update_self]
      refine ⟨hw, hz, ?_⟩
      rcases hwit with hh | ⟨a, b, c, e⟩
      · exact Or.inl hh
      · refine Or.inr ⟨a, List.mem_append_left _ b, ?_, e⟩
        rw [old z b]; exact c
    · have hm' : D.n + j' ∈ ord := hm.elim id (fun e' => absurd (by omega) e)
      rw [update_of_ne e, update_of_ne e, old _ hm']
      obtain ⟨a, b, c⟩ := h.snd_reg j' hj' hm'
      refine ⟨a, b, c.imp id (fun ⟨c1, c2, c3, c4⟩ => ⟨c1, List.mem_append_left _ c2, ?_, c4⟩)⟩
      rw [old _ c2]; exact c3
  · intro v hv hm
    rw [List.mem_append, List.mem_singleton] at hm
    have hm' : v ∈ ord := hm.elim id (fun e => absurd e (by omega))
    obtain ⟨a, b, c, d', e⟩ := h.snd_node v hv hm'
    refine ⟨a, b, c, List.mem_append_left _ d', ?_⟩
    show update T.dist (D.n + j) d v = update T.dist (D.n + j) d _ + 1
    rw [old v hm', old _ d']; exact e
  · intro o ho
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega), update_of_ne (by omega),
      update_of_ne (by omega)]
    exact h.dist.update (D.n + j) d o ho
  · intro v hv
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega), update_of_ne (by omega),
      update_of_ne (by omega), update_of_ne (by omega)]
    exact h.down v hv
  · intro i hi
    show σ' (H + 8 * D.n + i) = ((update T.ew j w i : ℕ) : ℤ)
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega), update_of_ne (by omega)]
    by_cases e : i = j
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne e]; exact h.ew i hi
  · intro i hi
    show σ' (H + 9 * D.n + i) = ((update T.ez j z i : ℕ) : ℤ)
    rw [e1 _ (by omega) (by omega), update_of_ne (by omega)]
    by_cases e : i = j
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
        update_of_ne e]
      exact h.ez i hi
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [e1 _ (by omega) (by omega)]
    by_cases c : i < ord.length
    · rw [List.getElem_append_left c, update_of_ne (by omega), update_of_ne (by omega),
        update_of_ne (by omega), update_of_ne (by omega)]
      exact h.q i c
    · have ei : i = ord.length := by omega
      subst ei
      rw [update_self, List.getElem_append_right le_rfl]
      simp
  · rw [e2, List.length_append, List.length_singleton]

theorem Mono.refl (T : Tab) : Mono T T := fun _ _ => rfl

theorem Mono.upd {T : Tab} {o d : ℕ} {a b c : ℕ → ℕ} (h : T.dist o = 0) :
    Mono T ⟨update T.dist o d, a, b, c⟩ := fun x hx =>
  update_of_ne (fun e => hx (by rw [e]; exact h)) _ _

end

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

variable {D : Data} {reg pc : ℕ → ℕ} {H lo free V : ℕ}

set_option maxHeartbeats 2000000 in
theorem term_spec (g : Good D reg pc) (L : Layout D H lo free V) {σ0 σ : Regs}
    (s : Stat D reg pc H lo free σ0) (fr : SFrame D.n H σ0 σ) {T : Tab} {ord : List ℕ}
    (h : BQ D reg pc H T ord σ) (two : Two D T ord) {w z : ℕ} (hw : w < D.n) (hz : z < D.n)
    (hwz : z ∈ nbr D.es w) (h86 : σ 86 = (w : ℤ)) (h87 : σ 87 = (z : ℤ)) :
    Runs V term σ (fun t σ' => t ≤ 40 ∧
      (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ Two D T' ord' ∧ Mono T T' ∧
        (Term D reg w z → T'.dist (D.n + reg w - 1) ≠ 0)) ∧
      (∀ a, a ≠ 90 → (a < 88 ∨ 100 ≤ a) → (a < H + 8 * D.n ∨ H + 15 * D.n ≤ a) → σ' a = σ a)) := by
  have hH := L.hH
  have hlo := L.hlo
  have hlf := L.hlf
  have hV := L.hV
  have hq := g.qn
  have n1 := g.n1
  have creg : ∀ x, x < 50 → σ x = σ0 x := fun x hx => fr x (by omega) (by omega)
  have c := s.c
  have t11 : σ 11 = ((0 : ℕ) : ℤ) := by rw [creg 11 (by omega)]; exact c.r11
  have arrf : ∀ a, H ≤ a → a < H + 3 * D.n → σ a = σ0 a := fun a h1 h2 =>
    fr a (by omega) (by omega)
  have rw_ : σ (H + D.n + w) = (reg w : ℤ) := by
    rw [arrf _ (by omega) (by omega)]; exact s.reg w hw
  have rz_ : σ (H + D.n + z) = (reg z : ℤ) := by
    rw [arrf _ (by omega) (by omega)]; exact s.reg z hz
  have rwle := g.regle w
  have rzle := g.regle z
  unfold term
  refine r_seq (r_addN (H + D.n) w (by rw [creg 21 (by omega)]; exact c.r21) h86 (by omega) ?_)
  refine r_seq (r_loadN (H + D.n + w) (reg w : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, rw_]) ?_)
  set σ1 := update (update σ 88 ((H + D.n + w : ℕ) : ℤ)) 88 (reg w : ℤ) with hσ1
  have p1 : ∀ a, a ≠ 88 → σ1 a = σ a := fun a ha => by
    rw [hσ1, update_of_ne ha, update_of_ne ha]
  have p88 : σ1 88 = (reg w : ℤ) := by rw [hσ1, update_self]
  clear_value σ1
  -- nothing to do
  have nothing : ∀ τ : Regs, (∀ a, a ≠ 88 → a ≠ 89 → a ≠ 91 → τ a = σ a) → ¬ Term D reg w z →
      (∃ T' ord', BQ D reg pc H T' ord' τ ∧ Two D T' ord' ∧ Mono T T' ∧
        (Term D reg w z → T'.dist (D.n + reg w - 1) ≠ 0)) ∧
      (∀ a, a ≠ 90 → (a < 88 ∨ 100 ≤ a) → (a < H + 8 * D.n ∨ H + 15 * D.n ≤ a) → τ a = σ a) := by
    intro τ e nt
    refine ⟨⟨T, ord, h.frame g (fun a h1 h2 => e a (by omega) (by omega) (by omega))
      (e 90 (by omega) (by omega) (by omega)), two, Mono.refl T, fun c => absurd c nt⟩,
      fun a a1 a2 _ => e a (by omega) (by omega) (by omega)⟩
  refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
  · rw [p88, p1 11 (by omega), t11] at h1
    have w0 : reg w = 0 := by
      have : reg w ≤ 0 := by exact_mod_cast h1
      omega
    exact r_skip ⟨by omega, nothing σ1 (fun a a1 _ _ => p1 a a1) (fun c => c.1 w0)⟩
  have w0 : reg w ≠ 0 := by
    rw [p88, p1 11 (by omega), t11] at h1
    intro e; exact h1 (by simp [e])
  refine r_seq (r_addN (H + D.n) z (by rw [p1 21 (by omega), creg 21 (by omega)]; exact c.r21)
    (by rw [p1 87 (by omega)]; exact h87) (by omega) ?_)
  refine r_seq (r_loadN (H + D.n + z) (reg z : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, p1, rz_]) ?_)
  set σ2 := update (update σ1 89 ((H + D.n + z : ℕ) : ℤ)) 89 (reg z : ℤ) with hσ2
  have p2 : ∀ a, a ≠ 88 → a ≠ 89 → σ2 a = σ a := fun a a1 a2 => by
    rw [hσ2, update_of_ne a2, update_of_ne a2, p1 a a1]
  have q89 : σ2 89 = (reg z : ℤ) := by rw [hσ2, update_self]
  have q88 : σ2 88 = (reg w : ℤ) := by
    rw [hσ2, update_of_ne (by omega), update_of_ne (by omega)]; exact p88
  clear_value σ2
  -- the action
  have act : ∀ τ : Regs, (∀ a, a ≠ 91 → τ a = σ2 a) → Term D reg w z →
      Runs V termAct τ (fun t σ' => t ≤ 18 ∧
        (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ Two D T' ord' ∧ Mono T T' ∧
          (Term D reg w z → T'.dist (D.n + reg w - 1) ≠ 0)) ∧
        (∀ a, a ≠ 90 → (a < 88 ∨ 100 ≤ a) → (a < H + 8 * D.n ∨ H + 15 * D.n ≤ a) →
          σ' a = σ a)) := by
    intro τ e ht
    have pt : ∀ a, a ≠ 88 → a ≠ 89 → a ≠ 91 → τ a = σ a := fun a a1 a2 a3 => by
      rw [e a a3, p2 a a1 a2]
    have t88 : τ 88 = (reg w : ℤ) := by rw [e 88 (by omega)]; exact q88
    obtain ⟨j, hj⟩ : ∃ j, reg w = j + 1 := ⟨reg w - 1, by omega⟩
    have jl : j < D.rg.length := by omega
    have wmem : w ∈ D.rg[j] := by
      obtain ⟨j', hj', e', hm⟩ := g.code.to_mem w w0
      have : j' = j := by omega
      subst this; exact hm
    have idx : D.n + reg w - 1 = D.n + j := by omega
    have ht' : BQ D reg pc H T ord τ := h.frame g (fun a h1 h2 => pt a (by omega) (by omega)
      (by omega)) (pt 90 (by omega) (by omega) (by omega))
    have hlen := ht'.len g
    unfold termAct
    refine r_seq (r_addN (H + 11 * D.n) D.n
      (by rw [pt 31 (by omega) (by omega) (by omega), creg 31 (by omega)]; exact c.r31)
      (by rw [pt 13 (by omega) (by omega) (by omega), creg 13 (by omega)]; exact c.r13)
      (by omega) ?_)
    refine r_seq (r_addN (H + 11 * D.n + D.n) (reg w) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, t88]) (by omega) ?_)
    refine r_seq (r_subN (H + 11 * D.n + D.n + reg w) 1 (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, pt, creg, c.r10]) (by omega) (by omega) ?_)
    have eaddr : H + 11 * D.n + D.n + reg w - 1 = H + 11 * D.n + (D.n + j) := by omega
    rw [eaddr]
    have dj : τ (H + 11 * D.n + (D.n + j)) = (T.dist (D.n + j) : ℤ) := ht'.dist _ (by omega)
    refine r_seq (r_loadN (H + 11 * D.n + (D.n + j)) (T.dist (D.n + j) : ℤ)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, dj]) ?_)
    set τ1 := update (update (update (update τ 92 ((H + 11 * D.n + D.n : ℕ) : ℤ)) 92
      ((H + 11 * D.n + D.n + reg w : ℕ) : ℤ)) 92 ((H + 11 * D.n + (D.n + j) : ℕ) : ℤ)) 93
      (T.dist (D.n + j) : ℤ) with hτ1
    have r1 : ∀ a, a ≠ 92 → a ≠ 93 → τ1 a = τ a := fun a a1 a2 => by
      rw [hτ1, update_of_ne a2, update_of_ne a1, update_of_ne a1, update_of_ne a1]
    have r92 : τ1 92 = ((H + 11 * D.n + (D.n + j) : ℕ) : ℤ) := by
      rw [hτ1, update_of_ne (by omega), update_self]
    have r93 : τ1 93 = (T.dist (D.n + j) : ℤ) := by rw [hτ1, update_self]
    clear_value τ1
    refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
    swap
    · have nz : T.dist (D.n + j) ≠ 0 := by
        rw [r93, r1 11 (by omega) (by omega), pt 11 (by omega) (by omega) (by omega), t11] at h2
        intro e0; exact h2 (by simp [e0])
      refine r_skip ⟨by omega, ⟨T, ord, ht'.frame g (fun a a1 a2 => r1 a (by omega) (by omega))
        (r1 90 (by omega) (by omega)), two, Mono.refl T, fun _ => by rw [idx]; exact nz⟩, ?_⟩
      intro a a1 a2 a3
      rw [r1 a (by omega) (by omega), pt a (by omega) (by omega) (by omega)]
    have z0 : T.dist (D.n + j) = 0 := by
      rw [r93, r1 11 (by omega) (by omega), pt 11 (by omega) (by omega) (by omega), t11] at h2
      have : T.dist (D.n + j) ≤ 0 := by exact_mod_cast h2
      omega
    have r12 : τ1 12 = ((2 : ℕ) : ℤ) := by
      rw [r1 12 (by omega) (by omega), pt 12 (by omega) (by omega) (by omega),
        creg 12 (by omega)]; exact c.r12
    have r10 : τ1 10 = ((1 : ℕ) : ℤ) := by
      rw [r1 10 (by omega) (by omega), pt 10 (by omega) (by omega) (by omega),
        creg 10 (by omega)]; exact c.r10
    have r13 : τ1 13 = (D.n : ℤ) := by
      rw [r1 13 (by omega) (by omega), pt 13 (by omega) (by omega) (by omega),
        creg 13 (by omega)]; exact c.r13
    have r28 : τ1 28 = ((H + 8 * D.n : ℕ) : ℤ) := by
      rw [r1 28 (by omega) (by omega), pt 28 (by omega) (by omega) (by omega),
        creg 28 (by omega)]; exact c.r28
    have r29 : τ1 29 = ((H + 9 * D.n : ℕ) : ℤ) := by
      rw [r1 29 (by omega) (by omega), pt 29 (by omega) (by omega) (by omega),
        creg 29 (by omega)]; exact c.r29
    have r32 : τ1 32 = ((H + 13 * D.n : ℕ) : ℤ) := by
      rw [r1 32 (by omega) (by omega), pt 32 (by omega) (by omega) (by omega),
        creg 32 (by omega)]; exact c.r32
    have r88 : τ1 88 = (reg w : ℤ) := by rw [r1 88 (by omega) (by omega)]; exact t88
    have r86 : τ1 86 = (w : ℤ) := by
      rw [r1 86 (by omega) (by omega), pt 86 (by omega) (by omega) (by omega)]; exact h86
    have r87 : τ1 87 = (z : ℤ) := by
      rw [r1 87 (by omega) (by omega), pt 87 (by omega) (by omega) (by omega)]; exact h87
    have r90 : τ1 90 = (ord.length : ℤ) := by
      rw [r1 90 (by omega) (by omega)]; exact ht'.r90
    refine r_seq (r_storeN (H + 11 * D.n + (D.n + j)) ((2 : ℕ) : ℤ) r92 r12 ?_)
    refine r_seq (r_subN (reg w) 1 (by simp (disch := omega) only [update_of_ne, r88])
      (by simp (disch := omega) only [update_of_ne, r10]) (by omega) (by omega) ?_)
    have ej : reg w - 1 = j := by omega
    rw [ej]
    refine r_seq (r_addN (H + 8 * D.n) j (by simp (disch := omega) only [update_of_ne, r28])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_storeN (H + 8 * D.n + j) (w : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, r86]) ?_)
    refine r_seq (r_addN (H + 9 * D.n) j (by simp (disch := omega) only [update_of_ne, r29])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_storeN (H + 9 * D.n + j) (z : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, r87]) ?_)
    refine r_seq (r_addN D.n j (by simp (disch := omega) only [update_of_ne, r13])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_addN (H + 13 * D.n) ord.length (by simp (disch := omega) only [update_of_ne, r32])
      (by simp (disch := omega) only [update_of_ne, r90]) (by omega) ?_)
    refine r_seq (r_storeN (H + 13 * D.n + ord.length) ((D.n + j : ℕ) : ℤ)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
    refine r_addN ord.length 1 (by simp (disch := omega) only [update_of_ne, r90])
      (by simp (disch := omega) only [update_of_ne, r10]) (by omega) ?_
    refine ⟨by omega, ⟨_, _, ht'.pushReg (σ' := _) g jl z0 le_rfl (by omega)
      (fun o ho => by rw [two.1 o ho]) wmem hwz (Or.inl ⟨rfl, ht⟩) ?_ (by rw [update_self]),
      ⟨?_, ?_⟩, Mono.upd z0, fun _ => by rw [idx]; simp⟩, ?_⟩
    · intro a a1 a2
      have : ∀ (f g : Regs) (x : ℕ) (v : ℤ), (a ≠ x → f a = g a) → update f x v a = update g x v a := by
        intro f g x v hh
        by_cases c : a = x
        · rw [c, update_self, update_self]
        · rw [update_of_ne c, update_of_ne c]; exact hh c
      rw [update_of_ne (by omega : a ≠ 90)]
      refine this _ _ _ _ (fun _ => ?_)
      rw [update_of_ne (by omega : a ≠ 97), update_of_ne (by omega : a ≠ 96)]
      refine this _ _ _ _ (fun _ => ?_)
      rw [update_of_ne (by omega : a ≠ 95)]
      refine this _ _ _ _ (fun _ => ?_)
      rw [update_of_ne (by omega : a ≠ 95), update_of_ne (by omega : a ≠ 94)]
      refine this _ _ _ _ (fun _ => ?_)
      exact r1 a (by omega) (by omega)
    · intro o ho
      rw [List.mem_append, List.mem_singleton] at ho
      show update T.dist (D.n + j) 2 o = 2
      rcases ho with ho | rfl
      · rw [update_of_ne (fun e0 => ht'.fresh (by omega) z0 (by rw [← e0]; exact ho))]
        exact two.1 o ho
      · rw [update_self]
    · intro v hv hm
      rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact two.2 v hv hm
      · omega
    · intro a a1 a2 a3
      have b1 : a < 92 ∨ 100 ≤ a := by omega
      have b2 : ord.length < D.n + D.rg.length := by
        have := nodup_length_le (l := ord ++ [D.n + j]) (n := D.n + D.rg.length)
          (by
            rw [List.nodup_append]
            exact ⟨ht'.nodup, by simp, fun x hx y hy e0 => ht'.fresh (o := D.n + j) (by omega) z0
              (by simp at hy; subst e0 hy; exact hx)⟩)
          (by
            intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact ht'.lt x hx
            · omega)
        first
          | exact Nat.lt_of_succ_le (by simpa [-Nat.add_one_le_iff] using this)
          | simpa using this
      repeat rw [update_of_ne (by omega)]
      rw [r1 a (by omega) (by omega), pt a (by omega) (by omega) (by omega)]
  have check : (reg z ≠ reg w) → Runs V termCheck σ2 (fun t σ' => t ≤ 23 ∧
      (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ Two D T' ord' ∧ Mono T T' ∧
        (Term D reg w z → T'.dist (D.n + reg w - 1) ≠ 0)) ∧
      (∀ a, a ≠ 90 → (a < 88 ∨ 100 ≤ a) → (a < H + 8 * D.n ∨ H + 15 * D.n ≤ a) →
        σ' a = σ a)) := by
    intro ne
    unfold termCheck
    refine r_ifle (fun h4 => ?_) (fun h4 => ?_)
    · have z0 : reg z = 0 := by
        rw [q89, p2 11 (by omega) (by omega), t11] at h4
        have : reg z ≤ 0 := by exact_mod_cast h4
        omega
      have dz : σ2 (H + z) = (D.deg z : ℤ) := by
        rw [p2 _ (by omega) (by omega), arrf _ (by omega) (by omega)]; exact s.deg z hz
      have dle := g.degle z
      refine r_seq (r_addN H z
        (by rw [p2 20 (by omega) (by omega), creg 20 (by omega)]; exact c.r20)
        (by rw [p2 87 (by omega) (by omega)]; exact h87) (by omega) ?_)
      refine r_seq (r_loadN (H + z) (D.deg z : ℤ) (by simp (disch := omega) only [update_self])
        (by simp (disch := omega) only [update_of_ne, dz]) ?_)
      set σ3 := update (update σ2 91 ((H + z : ℕ) : ℤ)) 91 (D.deg z : ℤ) with hσ3
      have p3 : ∀ a, a ≠ 91 → σ3 a = σ2 a := fun a ha => by
        rw [hσ3, update_of_ne ha, update_of_ne ha]
      have s91 : σ3 91 = (D.deg z : ℤ) := by rw [hσ3, update_self]
      clear_value σ3
      have e14 : σ3 14 = (D.k : ℤ) := by
        rw [p3 14 (by omega), p2 14 (by omega) (by omega), creg 14 (by omega)]; exact c.r14
      refine r_ifle (fun h5 => ?_) (fun h5 => ?_)
      · rw [s91, e14] at h5
        have dk : D.deg z ≤ D.k := by exact_mod_cast h5
        refine r_mono (act σ3 p3 ⟨w0, ne, Or.inl dk⟩) (fun t σ' hh => ⟨by omega, hh.2⟩)
      · rw [s91, e14] at h5
        have dk : ¬ D.deg z ≤ D.k := fun c => h5 (by exact_mod_cast c)
        refine r_skip ⟨by omega, nothing σ3 (fun a a1 a2 a3 => by rw [p3 a a3, p2 a a1 a2])
          (fun c => ?_)⟩
        rcases c.2.2 with c | c
        exacts [dk c, c z0]
    · have z0 : reg z ≠ 0 := by
        rw [q89, p2 11 (by omega) (by omega), t11] at h4
        intro e0; exact h4 (by simp [e0])
      exact r_mono (act σ2 (fun _ _ => rfl) ⟨w0, ne, Or.inr z0⟩)
        (fun t σ' hh => ⟨by omega, hh.2⟩)
  refine r_ifle (fun h2 => r_ifle (fun h3 => ?_) (fun h3 => ?_)) (fun h2 => ?_)
  · rw [q88, q89] at h2 h3
    have eq : reg z = reg w := by
      have a : reg z ≤ reg w := by exact_mod_cast h2
      have b : reg w ≤ reg z := by exact_mod_cast h3
      omega
    exact r_skip ⟨by omega, nothing σ2 (fun a a1 a2 _ => p2 a a1 a2) (fun c => c.2.1 eq)⟩
  · rw [q88, q89] at h3
    have ne : reg z ≠ reg w := fun e0 => h3 (by rw [e0])
    exact r_mono (check ne) (fun t σ' hh => ⟨by omega, hh.2⟩)
  · rw [q88, q89] at h2
    have ne : reg z ≠ reg w := fun e0 => h2 (by rw [e0])
    exact r_mono (check ne) (fun t σ' hh => ⟨by omega, hh.2⟩)

theorem _root_.MinDegST.Chains.chk_scan_spec (g : Good D reg pc) (L : Layout D H lo free V) {σ : Regs}
    (s : Stat D reg pc H lo free σ) {aEs : ℕ} (h17 : σ 17 = (aEs : ℤ))
    (hin : Seg σ aEs (pairs D.es)) (h100 : 100 ≤ aEs) (haH : aEs + 2 * D.es.length ≤ H)
    (hz : ∀ a, H + 8 * D.n ≤ a → a < H + 15 * D.n → σ a = 0) :
    Runs V scan σ (fun t σ' => t ≤ 100 * D.es.length + 10 ∧
      (∃ T ord, BQ D reg pc H T ord σ' ∧ Two D T ord ∧
        (∀ w < D.n, ∀ z ∈ nbr D.es w, Term D reg w z → T.dist (D.n + reg w - 1) ≠ 0)) ∧
      SFrame D.n H σ σ') := by
  have hH := L.hH
  have hlo := L.hlo
  have hlf := L.hlf
  have hV := L.hV
  have hq := g.qn
  have n1 := g.n1
  have c := s.c
  unfold scan
  refine r_seq (r_constN 0 (by omega) ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  set σ1 := update (update (update σ 90 ((0 : ℕ) : ℤ)) 50 (update σ 90 ((0 : ℕ) : ℤ) 17)) 51
    ((0 : ℕ) : ℤ) with hσ1
  have p1 : ∀ a, a ≠ 90 → a ≠ 50 → a ≠ 51 → σ1 a = σ a := fun a a1 a2 a3 => by
    rw [hσ1, update_of_ne a3, update_of_ne a2, update_of_ne a1]
  have p50 : σ1 50 = ((aEs + 2 * 0 : ℕ) : ℤ) := by
    rw [hσ1, update_of_ne (by omega), update_self, update_of_ne (by omega), h17, Nat.mul_zero,
      Nat.add_zero]
  have p51 : σ1 51 = 0 := by rw [hσ1, update_self]; rfl
  have p90 : σ1 90 = ((0 : ℕ) : ℤ) := by
    rw [hσ1, update_of_ne (by omega), update_of_ne (by omega), update_self]
  have p16 : σ1 16 = (D.es.length : ℤ) := by
    rw [p1 16 (by omega) (by omega) (by omega)]; exact c.r16
  clear_value σ1
  have zero : ∀ a len, H + 8 * D.n ≤ a → a + len ≤ H + 15 * D.n → Arr σ1 a len (fun _ => 0) := by
    intro a len a1 a2 i hi
    rw [p1 _ (by omega) (by omega) (by omega), hz _ (by omega) (by omega)]
    rfl
  have b0 : BQ D reg pc H ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ [] σ1 := by
    refine ⟨List.nodup_nil, by simp, by simp, List.Pairwise.nil, by simp, by simp,
      fun j _ h => absurd h (by simp), fun v _ h => absurd h (by simp),
      zero _ _ (by omega) (by omega), zero _ _ (by omega) (by omega),
      zero _ _ (by omega) (by omega), zero _ _ (by omega) (by omega), by simp, p90⟩
  refine r_count (N := D.es.length) (c := 95) (fun i τ => (∃ T ord, BQ D reg pc H T ord τ ∧
      Two D T ord ∧ (∀ e ∈ D.es.take i,
        (Term D reg e.1 e.2 → T.dist (D.n + reg e.1 - 1) ≠ 0) ∧
        (Term D reg e.2 e.1 → T.dist (D.n + reg e.2 - 1) ≠ 0))) ∧
      τ 50 = ((aEs + 2 * i : ℕ) : ℤ) ∧ SFrame D.n H σ τ)
    ⟨⟨_, [], b0, ⟨by simp, by simp⟩, by simp⟩, p50,
      fun a a1 a2 => p1 a (by omega) (by omega) (by omega)⟩ p51 p16 ?_ ?_
  swap
  · rintro k σ' hk ⟨⟨T, ord, h, two, cl⟩, _, fr⟩ _ _
    refine ⟨by omega, ⟨T, ord, h, two, ?_⟩, fr⟩
    intro w _ z hz' ht
    rw [List.take_length] at cl
    rcases (mem_nbr _ _ _).1 hz' with e | e
    · exact (cl _ e).1 ht
    · exact (cl _ e).2 ht
  rintro i hi τ ⟨⟨T, ord, h, two, cl⟩, h50, fr⟩ h51 h16
  obtain ⟨u, v, huv⟩ : ∃ u v, D.es[i] = (u, v) := ⟨_, _, rfl⟩
  have hu : u < D.n := by have := (g.eslt _ (List.getElem_mem hi)).1; rwa [huv] at this
  have hv : v < D.n := by have := (g.eslt _ (List.getElem_mem hi)).2; rwa [huv] at this
  have pg := pairs_get hin i hi
  rw [huv] at pg
  have m1 : τ (aEs + 2 * i) = (u : ℤ) := by rw [fr _ (by omega) (by omega)]; exact pg.1
  have m2 : τ (aEs + 2 * i + 1) = (v : ℤ) := by rw [fr _ (by omega) (by omega)]; exact pg.2
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by rw [fr 10 (by omega) (by omega)]; exact c.r10
  have uv : v ∈ nbr D.es u := (mem_nbr _ _ _).2 (Or.inl (huv ▸ List.getElem_mem hi))
  have vu : u ∈ nbr D.es v := (nbr_symm _ _ _).1 uv
  unfold scanBody
  refine r_seq (r_loadN (aEs + 2 * i) (u : ℤ) h50 m1 ?_)
  refine r_seq (r_addN (aEs + 2 * i) 1 (by simp (disch := omega) only [update_of_ne, h50])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_seq (r_loadN (aEs + 2 * i + 1) (v : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, m2]) ?_)
  refine r_seq (r_addN (aEs + 2 * i + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_copy ?_)
  set τ1 := update (update (update (update (update (update τ 52 (u : ℤ)) 50
    ((aEs + 2 * i + 1 : ℕ) : ℤ)) 53 (v : ℤ)) 50 ((aEs + 2 * i + 1 + 1 : ℕ) : ℤ)) 86 (u : ℤ)) 87
    (v : ℤ) with hτ1
  have e1 : update (update (update (update (update τ 52 (u : ℤ)) 50 ((aEs + 2 * i + 1 : ℕ) : ℤ)) 53
      (v : ℤ)) 50 ((aEs + 2 * i + 1 + 1 : ℕ) : ℤ)) 86 (update (update (update (update τ 52 (u : ℤ))
      50 ((aEs + 2 * i + 1 : ℕ) : ℤ)) 53 (v : ℤ)) 50 ((aEs + 2 * i + 1 + 1 : ℕ) : ℤ) 52) =
      update (update (update (update (update τ 52 (u : ℤ)) 50 ((aEs + 2 * i + 1 : ℕ) : ℤ)) 53
      (v : ℤ)) 50 ((aEs + 2 * i + 1 + 1 : ℕ) : ℤ)) 86 (u : ℤ) := by
    simp (disch := omega) only [update_of_ne, update_self]
  have e2 : (update (update (update (update (update τ 52 (u : ℤ)) 50 ((aEs + 2 * i + 1 : ℕ) : ℤ)) 53
      (v : ℤ)) 50 ((aEs + 2 * i + 1 + 1 : ℕ) : ℤ)) 86 (u : ℤ)) 53 = (v : ℤ) := by
    simp (disch := omega) only [update_of_ne, update_self]
  rw [e1, e2, ← hτ1]
  have q1 : ∀ a, a ≠ 50 → a ≠ 52 → a ≠ 53 → a ≠ 86 → a ≠ 87 → τ1 a = τ a := by
    intro a a1 a2 a3 a4 a5
    rw [hτ1]
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4,
      update_of_ne a5]
  have q50 : τ1 50 = ((aEs + 2 * (i + 1) : ℕ) : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]; congr 1
  have q52 : τ1 52 = (u : ℤ) := by rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q53 : τ1 53 = (v : ℤ) := by rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q86 : τ1 86 = (u : ℤ) := by rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q87 : τ1 87 = (v : ℤ) := by rw [hτ1, update_self]
  clear_value τ1
  clear hτ1 e1 e2
  have fr1 : SFrame D.n H σ τ1 := fun a a1 a2 => by
    rw [q1 a (by omega) (by omega) (by omega) (by omega) (by omega)]; exact fr a a1 a2
  have h1 : BQ D reg pc H T ord τ1 := h.frame g
    (fun a a1 a2 => q1 a (by omega) (by omega) (by omega) (by omega) (by omega))
    (q1 90 (by omega) (by omega) (by omega) (by omega) (by omega))
  refine r_seq (r_mono (term_spec g L s fr1 h1 two hu hv uv q86 q87) ?_)
  rintro k1 τ2 ⟨hk1, ⟨T2, ord2, h2, two2, mono2, cl2⟩, f2⟩
  have low : ∀ a, a ≠ 90 → a < 88 → τ2 a = τ1 a := fun a a1 a2 => f2 a a1 (by omega) (by omega)
  refine r_seq (r_copy ?_)
  refine r_seq (r_copy ?_)
  set τ3 := update (update τ2 86 (τ2 53)) 87 (update τ2 86 (τ2 53) 52) with hτ3
  have q3 : ∀ a, a ≠ 86 → a ≠ 87 → τ3 a = τ2 a := fun a a1 a2 => by
    rw [hτ3, update_of_ne a2, update_of_ne a1]
  have s86 : τ3 86 = (v : ℤ) := by
    rw [hτ3, update_of_ne (by omega), update_self, low 53 (by omega) (by omega)]; exact q53
  have s87 : τ3 87 = (u : ℤ) := by
    rw [hτ3, update_self, update_of_ne (by omega), low 52 (by omega) (by omega)]; exact q52
  clear_value τ3
  have fr3 : SFrame D.n H σ τ3 := fun a a1 a2 => by
    rw [q3 a (by omega) (by omega), f2 a (by omega) (by omega) (by omega)]; exact fr1 a a1 a2
  have h3 : BQ D reg pc H T2 ord2 τ3 := h2.frame g
    (fun a a1 a2 => q3 a (by omega) (by omega)) (q3 90 (by omega) (by omega))
  refine r_seq (r_mono (term_spec g L s fr3 h3 two2 hv hu vu s86 s87) ?_)
  rintro k2 τ4 ⟨hk2, ⟨T4, ord4, h4, two4, mono4, cl4⟩, f4⟩
  have low4 : ∀ a, a ≠ 90 → a < 86 → τ4 a = τ1 a := fun a a1 a2 => by
    rw [f4 a a1 (by omega) (by omega), q3 a (by omega) (by omega), low a a1 (by omega)]
  have u51 : τ4 51 = (i : ℤ) := by
    rw [low4 51 (by omega) (by omega),
      q1 51 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h51
  have u10 : τ4 10 = ((1 : ℕ) : ℤ) := by
    rw [low4 10 (by omega) (by omega),
      q1 10 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact t10
  refine r_addN i 1 u51 u10 (by omega) ?_
  have fin : ∀ a, a ≠ 51 → update τ4 51 ((i + 1 : ℕ) : ℤ) a = τ4 a := fun a ha => update_of_ne ha _ _
  refine ⟨by omega, ⟨⟨T4, ord4, h4.frame g (fun a a1 a2 => fin a (by omega)) (fin 90 (by omega)),
    two4, ?_⟩, ?_, ?_⟩, by rw [update_self], ?_⟩
  · intro e he
    rw [List.take_succ_eq_append_getElem hi, huv, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · refine ⟨fun ht => ?_, fun ht => ?_⟩
      · have a := (cl e he).1 ht
        rw [mono4 _ (by rw [mono2 _ a]; exact a), mono2 _ a]; exact a
      · have a := (cl e he).2 ht
        rw [mono4 _ (by rw [mono2 _ a]; exact a), mono2 _ a]; exact a
    · refine ⟨fun ht => ?_, fun ht => ?_⟩
      · have a := cl2 ht
        rw [mono4 _ a]; exact a
      · exact cl4 ht
  · rw [fin 50 (by omega), low4 50 (by omega) (by omega)]; exact q50
  · intro a a1 a2
    rw [fin a (by omega), f4 a (by omega) (by omega) (by omega), q3 a (by omega) (by omega),
      f2 a (by omega) (by omega) (by omega)]
    exact fr1 a a1 a2
  · rw [fin 16 (by omega), low4 16 (by omega) (by omega),
      q1 16 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h16

end MinDegST.Enc
end

theorem solution : type_of% @MinDegST.Chains.chk_scan_spec := @MinDegST.Chains.chk_scan_spec
