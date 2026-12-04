-- Prove2me | solution 1 for MinDegST.Chains.build_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T23:12:35.61265+00:00
-- url     : https://prove2.me/submissions/60ff5bef-dfc9-49f7-8692-fa5a64ff903a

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

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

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

theorem addEdge_length (g : ℕ → List ℕ) (a b v : ℕ) :
    (addEdge g a b v).length = (g v).length + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  unfold addEdge
  by_cases hb : v = b
  · subst hb
    by_cases ha : v = a
    · subst ha; simp
    · simp [ha]
  · by_cases ha : v = a
    · subst ha; simp [hb]
    · simp [ha, hb]

theorem nbrFrom_snoc (g : ℕ → List ℕ) (e : ℕ × ℕ) (es) :
    nbrFrom g (es ++ [e]) = addEdge (nbrFrom g es) e.1 e.2 := by
  simp [nbrFrom]

theorem nbr_snoc_length (es : List (ℕ × ℕ)) (e : ℕ × ℕ) (v : ℕ) :
    (nbr (es ++ [e]) v).length =
      (nbr es v).length + (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0) := by
  unfold nbr
  rw [nbrFrom_snoc, addEdge_length]

theorem nbr_length_le (es : List (ℕ × ℕ)) (v : ℕ) : (nbr es v).length ≤ 2 * es.length := by
  induction es using List.reverseRecOn with
  | nil => simp [nbr, nbrFrom]
  | append_singleton es e ih =>
    rw [nbr_snoc_length, List.length_append, List.length_singleton]
    split <;> split <;> omega

theorem LL.mono {σ σ' : Regs} {lo free free' : ℕ} (hf : free ≤ free')
    (e : ∀ x, lo ≤ x → x < free → σ' x = σ x) :
    ∀ {l : List ℕ} {p : ℕ}, LL σ lo free p l → LL σ' lo free' p l := by
  intro l
  induction l with
  | nil => intro p h; exact h
  | cons v t ih =>
    rintro p ⟨h1, h2, h3, nx, h4, h5⟩
    refine ⟨h1, by omega, ?_, nx, ?_, ih h5⟩
    · rw [e p h1 (by omega)]; exact h3
    · rw [e (p + 1) (by omega) (by omega)]; exact h4

theorem Lists.frame {σ σ' : Regs} {h n lo free : ℕ} {g : ℕ → List ℕ}
    (hl : Lists σ h n lo free g) (e1 : ∀ x, h ≤ x → x < h + n → σ' x = σ x)
    (e2 : ∀ x, lo ≤ x → x < free → σ' x = σ x) : Lists σ' h n lo free g := by
  intro v hv
  obtain ⟨p, hp, hll⟩ := hl v hv
  exact ⟨p, by rw [e1 _ (by omega) (by omega)]; exact hp, hll.mono le_rfl e2⟩

theorem Arr.frame {σ σ' : Regs} {a len : ℕ} {f : ℕ → ℕ} (h : Arr σ a len f)
    (e : ∀ x, a ≤ x → x < a + len → σ' x = σ x) : Arr σ' a len f := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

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

theorem push_raw {V : ℕ} {σ : Regs} {h w free : ℕ} (h40 : σ 40 = (h : ℤ)) (h41 : σ 41 = (w : ℤ))
    (h34 : σ 34 = (free : ℤ)) (h10 : σ 10 = ((1 : ℕ) : ℤ)) (hh : 100 ≤ h) (hhf : h < free)
    (hV : free + 2 ≤ V) :
    Runs V push σ (fun t σ' => t = 6 ∧ σ' free = (w : ℤ) ∧ σ' (free + 1) = σ h ∧
      σ' h = (free : ℤ) ∧ σ' 34 = ((free + 2 : ℕ) : ℤ) ∧
      (∀ a, a ≠ 34 → a ≠ 42 → a ≠ 43 → a ≠ free → a ≠ free + 1 → a ≠ h → σ' a = σ a)) := by
  unfold push
  refine r_seq (r_storeN free (w : ℤ) h34 h41 ?_)
  refine r_seq (r_addN free 1 (by simp (disch := omega) only [update_of_ne, h34])
    (by simp (disch := omega) only [update_of_ne, h10]) (by omega) ?_)
  refine r_seq (r_loadN h (σ h) (by simp (disch := omega) only [update_of_ne, h40])
    (by simp (disch := omega) only [update_of_ne]) ?_)
  refine r_seq (r_storeN (free + 1) (σ h) (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_seq (r_storeN h (free : ℤ) (by simp (disch := omega) only [update_of_ne, h40])
    (by simp (disch := omega) only [update_of_ne, h34]) ?_)
  refine r_addN (free + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h10]) (by omega) ?_
  refine ⟨rfl, ?_, ?_, ?_, by rw [update_self], ?_⟩
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  · intro a h1 h2 h3 h4 h5 h6
    simp only [update_of_ne h1, update_of_ne h2, update_of_ne h3, update_of_ne h4,
      update_of_ne h5, update_of_ne h6]

theorem push_spec {V : ℕ} {σ : Regs} {hd n lo free x w : ℕ} {g : ℕ → List ℕ}
    (hl : Lists σ hd n lo free g) (hx : x < n) (h40 : σ 40 = ((hd + x : ℕ) : ℤ))
    (h41 : σ 41 = (w : ℤ)) (h34 : σ 34 = (free : ℤ)) (h10 : σ 10 = ((1 : ℕ) : ℤ))
    (hhd : 100 ≤ hd) (hlo : hd + n ≤ lo) (hlf : lo ≤ free) (hV : free + 2 ≤ V) :
    Runs V push σ (fun t σ' => t = 6 ∧ Lists σ' hd n lo (free + 2) (update g x (w :: g x)) ∧
      σ' 34 = ((free + 2 : ℕ) : ℤ) ∧
      (∀ a, a ≠ 34 → a ≠ 42 → a ≠ 43 → a ≠ hd + x → a < free → σ' a = σ a)) := by
  refine r_mono (push_raw h40 h41 h34 h10 (by omega) (by omega) hV) ?_
  rintro t σ' ⟨ht, e1, e2, e3, e4, e⟩
  have eold : ∀ a, lo ≤ a → a < free → σ' a = σ a := fun a h1 h2 =>
    e a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨ht, ?_, e4, fun a h1 h2 h3 h4 h5 => e a h1 h2 h3 (by omega) (by omega) h4⟩
  intro v hv
  obtain ⟨p, hp, hll⟩ := hl v hv
  by_cases hvx : v = x
  · subst hvx
    refine ⟨free, e3, ?_⟩
    rw [update_self]
    refine ⟨hlf, le_rfl, e1, p, by rw [e2]; exact hp, hll.mono (by omega) eold⟩
  · refine ⟨p, ?_, ?_⟩
    · rw [e _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hp
    · rw [update_of_ne hvx]; exact hll.mono (by omega) eold

theorem incr_spec {V : ℕ} {σ : Regs} {d x dr xr v y : ℕ} (hd : σ dr = (d : ℤ))
    (hx : σ xr = (x : ℤ)) (h10 : σ 10 = ((1 : ℕ) : ℤ)) (hv : σ (d + x) = (v : ℤ))
    (hd1 : 100 ≤ d) (hy : y = v + 1) (hV : d + x + v + 1 ≤ V) :
    Runs V (incr dr xr) σ (fun t σ' => t = 4 ∧ σ' (d + x) = (y : ℤ) ∧
      (∀ a, a ≠ 54 → a ≠ 55 → a ≠ d + x → σ' a = σ a)) := by
  unfold incr
  refine r_seq (r_addN d x hd hx (by omega) ?_)
  refine r_seq (r_loadN (d + x) (v : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hv]) ?_)
  refine r_seq (r_addN v 1 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h10]) (by omega) ?_)
  refine r_storeN (d + x) ((v + 1 : ℕ) : ℤ) (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) ?_
  refine ⟨rfl, by rw [update_self, hy], fun a h1 h2 h3 => ?_⟩
  simp only [update_of_ne h1, update_of_ne h2, update_of_ne h3]

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

structure BInv (hr dr pr cr n hd dg P C lo free : ℕ) (es : List (ℕ × ℕ)) (g : ℕ → List ℕ)
    (f : ℕ → ℕ) (σ0 : Regs) (m : ℕ) (σ : Regs) : Prop where
  lists : Lists σ hd n lo (free + 4 * m) (nbrFrom g (es.take m))
  degs : Arr σ dg n (fun v => f v + (nbr (es.take m) v).length)
  r34 : σ 34 = ((free + 4 * m : ℕ) : ℤ)
  r50 : σ 50 = ((P + 2 * m : ℕ) : ℤ)
  frame : BFrame hd n dg free σ0 σ

set_option maxHeartbeats 2000000 in
theorem _root_.MinDegST.Chains.chk_build_spec {V : ℕ} {σ : Regs} {hr dr pr cr n hd dg P lo free : ℕ} {es : List (ℕ × ℕ)}
    {g : ℕ → List ℕ} {f : ℕ → ℕ}
    (hreg : hr < 34 ∧ dr < 34 ∧ pr < 34 ∧ cr < 34)
    (h10 : σ 10 = ((1 : ℕ) : ℤ)) (e1 : σ hr = (hd : ℤ)) (e2 : σ dr = (dg : ℤ))
    (e3 : σ pr = (P : ℤ)) (e4 : σ cr = (es.length : ℤ)) (h34 : σ 34 = (free : ℤ))
    (hin : Seg σ P (pairs es)) (hlt : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hl : Lists σ hd n lo free g) (hdg : Arr σ dg n f)
    (hP : 100 ≤ P) (hPhd : P + 2 * es.length ≤ hd) (hPdg : P + 2 * es.length ≤ dg)
    (hhd : 100 ≤ hd) (hdg1 : 100 ≤ dg) (hlo : hd + n ≤ lo) (hdlo : dg + n ≤ lo)
    (hdis : hd + n ≤ dg ∨ dg + n ≤ hd) (hlf : lo ≤ free)
    (hf : ∀ v < n, f v ≤ free) (hV : 2 * free + 6 * es.length + 10 ≤ V) :
    Runs V (build hr dr pr cr) σ (fun t σ' => t ≤ 40 * es.length + 10 ∧
      Lists σ' hd n lo (free + 4 * es.length) (nbrFrom g es) ∧
      Arr σ' dg n (fun v => f v + (nbr es v).length) ∧
      σ' 34 = ((free + 4 * es.length : ℕ) : ℤ) ∧ BFrame hd n dg free σ σ') := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hreg
  have n34 : ∀ r, r = hr ∨ r = dr ∨ r = pr ∨ r = cr → r < 34 := by
    rintro r (rfl | rfl | rfl | rfl) <;> assumption
  unfold build
  refine r_seq (r_copy ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  set σ1 := update (update σ 50 (σ pr)) 51 ((0 : ℕ) : ℤ) with hσ1
  have e50 : σ1 50 = (P : ℤ) := by
    rw [hσ1, update_of_ne (by omega), update_self, e3]
  have e1o : ∀ a, a ≠ 50 → a ≠ 51 → σ1 a = σ a := fun a h1 h2 => by
    rw [hσ1, update_of_ne h2, update_of_ne h1]
  have base : BInv hr dr pr cr n hd dg P es.length lo free es g f σ 0 σ1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.take_zero, Nat.mul_zero, Nat.add_zero]
      exact hl.frame (fun x h1 h2 => e1o x (by omega) (by omega))
        (fun x h1 h2 => e1o x (by omega) (by omega))
    · have : (fun v => f v + (nbr (es.take 0) v).length) = f := by
        funext v; simp [nbr, nbrFrom]
      rw [this]
      exact hdg.frame (fun x h1 h2 => e1o x (by omega) (by omega))
    · rw [e1o _ (by omega) (by omega), h34, Nat.mul_zero, Nat.add_zero]
    · rw [e50, Nat.mul_zero, Nat.add_zero]
    · intro a _ h2 _ _ _
      exact e1o a (by omega) (by omega)
  refine r_count (N := es.length) (c := 34) (BInv hr dr pr cr n hd dg P es.length lo free es g f σ)
    base (by rw [hσ1, update_self]; rfl) (by rw [e1o cr (by omega) (by omega), e4]) ?_ ?_
  swap
  · intro k σ' hk h _ _
    have et : es.take es.length = es := List.take_length
    have h1 := h.lists
    have h2 := h.degs
    rw [et] at h1 h2
    exact ⟨by omega, h1, h2, h.r34, h.frame⟩
  intro m hm τ h h51 hcr
  -- registers that survive
  have reg : ∀ r, r < 34 → τ r = σ r := fun r hr' =>
    h.frame r (by omega) (by omega) (by omega) (by omega) (by omega)
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by rw [reg 10 (by omega)]; exact h10
  have thr : τ hr = (hd : ℤ) := by rw [reg hr hr1]; exact e1
  have tdr : τ dr = (dg : ℤ) := by rw [reg dr hr2]; exact e2
  have inp : ∀ a, P ≤ a → a < P + 2 * es.length → τ a = σ a := fun a h1 h2 =>
    h.frame a (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u, v, huv⟩ : ∃ u v, es[m] = (u, v) := ⟨_, _, rfl⟩
  have hu : u < n := by
    have := (hlt _ (List.getElem_mem hm)).1; rwa [huv] at this
  have hv : v < n := by
    have := (hlt _ (List.getElem_mem hm)).2; rwa [huv] at this
  have pg := pairs_get hin m hm
  rw [huv] at pg
  have m1 : τ (P + 2 * m) = (u : ℤ) := by rw [inp _ (by omega) (by omega)]; exact pg.1
  have m2 : τ (P + 2 * m + 1) = (v : ℤ) := by rw [inp _ (by omega) (by omega)]; exact pg.2
  unfold buildBody
  refine r_seq (r_loadN (P + 2 * m) (u : ℤ) h.r50 m1 ?_)
  refine r_seq (r_addN (P + 2 * m) 1 (by simp (disch := omega) only [update_of_ne, h.r50])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_seq (r_loadN (P + 2 * m + 1) (v : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, m2]) ?_)
  refine r_seq (r_addN (P + 2 * m + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_seq (r_addN hd u (by simp (disch := omega) only [update_of_ne, thr])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_copy ?_)
  set τ1 := update (update (update (update (update (update τ 52 (u : ℤ)) 50
    ((P + 2 * m + 1 : ℕ) : ℤ)) 53 (v : ℤ)) 50 ((P + 2 * m + 1 + 1 : ℕ) : ℤ)) 40
    ((hd + u : ℕ) : ℤ)) 41 (update (update (update (update (update τ 52 (u : ℤ)) 50
    ((P + 2 * m + 1 : ℕ) : ℤ)) 53 (v : ℤ)) 50 ((P + 2 * m + 1 + 1 : ℕ) : ℤ)) 40
    ((hd + u : ℕ) : ℤ) 53) with hτ1
  have o1 : ∀ a, a ≠ 40 → a ≠ 41 → a ≠ 50 → a ≠ 52 → a ≠ 53 → τ1 a = τ a := by
    intro a h1 h2 h3 h4 h5
    rw [hτ1]; simp only [update_of_ne h1, update_of_ne h2, update_of_ne h3, update_of_ne h4,
      update_of_ne h5]
  have a40 : τ1 40 = ((hd + u : ℕ) : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have a41 : τ1 41 = (v : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have a50 : τ1 50 = ((P + 2 * (m + 1) : ℕ) : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    congr 1
  have a52 : τ1 52 = (u : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have a53 : τ1 53 = (v : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  clear_value τ1
  have l1 : Lists τ1 hd n lo (free + 4 * m) (nbrFrom g (es.take m)) :=
    h.lists.frame (fun x h1 h2 => o1 x (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun x h1 h2 => o1 x (by omega) (by omega) (by omega) (by omega) (by omega))
  refine r_seq (r_mono (push_spec l1 hu a40 a41
    (by rw [o1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r34)
    (by rw [o1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t10)
    hhd hlo (by omega) (by omega)) ?_)
  rintro k1 τ2 ⟨hk1, l2, f2, o2⟩
  have b : ∀ a, a < 100 → a ≠ 34 → a ≠ 42 → a ≠ 43 → τ2 a = τ1 a := fun a h1 h2 h3 h4 =>
    o2 a h2 h3 h4 (by omega) (by omega)
  refine r_seq (r_addN hd v
    (by rw [b hr (by omega) (by omega) (by omega) (by omega),
      o1 hr (by omega) (by omega) (by omega) (by omega) (by omega)]; exact thr)
    (by rw [b 53 (by omega) (by omega) (by omega) (by omega)]; exact a53) (by omega) ?_)
  refine r_seq (r_copy ?_)
  set τ3 := update (update τ2 40 ((hd + v : ℕ) : ℤ)) 41 (update τ2 40 ((hd + v : ℕ) : ℤ) 52)
    with hτ3
  have o3 : ∀ a, a ≠ 40 → a ≠ 41 → τ3 a = τ2 a := fun a h1 h2 => by
    rw [hτ3, update_of_ne h2, update_of_ne h1]
  have c40 : τ3 40 = ((hd + v : ℕ) : ℤ) := by
    rw [hτ3, update_of_ne (by omega), update_self]
  have c41 : τ3 41 = (u : ℤ) := by
    rw [hτ3, update_self, update_of_ne (by omega), b 52 (by omega) (by omega) (by omega) (by omega)]
    exact a52
  clear_value τ3
  have l3 := l2.frame (σ' := τ3) (fun x h1 h2 => o3 x (by omega) (by omega))
    (fun x h1 h2 => o3 x (by omega) (by omega))
  refine r_seq (r_mono (push_spec l3 hv c40 c41
    (by rw [o3 _ (by omega) (by omega)]; exact f2)
    (by rw [o3 _ (by omega) (by omega), b 10 (by omega) (by omega) (by omega) (by omega),
      o1 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t10)
    hhd hlo (by omega) (by omega)) ?_)
  rintro k2 τ4 ⟨hk2, l4, f4, o4⟩
  -- registers and arrays after the two pushes
  have q4 : ∀ a, a < free → a ≠ 34 → (a < 40 ∨ 100 ≤ a ∨ 44 ≤ a) → a ≠ 50 → a ≠ 52 → a ≠ 53 →
      a ≠ hd + u → a ≠ hd + v → τ4 a = τ a := by
    intro a h1 h2 h3 h4 h5 h6 h7 h8
    rw [o4 a h2 (by omega) (by omega) h8 (by omega), o3 a (by omega) (by omega),
      o2 a h2 (by omega) (by omega) h7 (by omega), o1 a (by omega) (by omega) h4 h5 h6]
  have r4 : ∀ a, a = 50 ∨ a = 52 ∨ a = 53 → τ4 a = τ1 a := by
    intro a ha
    rw [o4 a (by omega) (by omega) (by omega) (by omega) (by omega), o3 a (by omega) (by omega),
      o2 a (by omega) (by omega) (by omega) (by omega) (by omega)]
  have u52 : τ4 52 = (u : ℤ) := by rw [r4 _ (by omega)]; exact a52
  have u53 : τ4 53 = (v : ℤ) := by rw [r4 _ (by omega)]; exact a53
  have u10 : τ4 10 = ((1 : ℕ) : ℤ) := by
    rw [q4 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact t10
  have udr : τ4 dr = (dg : ℤ) := by
    rw [q4 dr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact tdr
  have d4 : Arr τ4 dg n (fun w => f w + (nbr (es.take m) w).length) :=
    h.degs.frame (fun x h1 h2 => q4 x (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
  have lenb : ∀ w, (nbr (es.take m) w).length ≤ 2 * m := fun w =>
    le_trans (nbr_length_le _ _) (by rw [List.length_take]; omega)
  have fu := hf u hu
  have fv := hf v hv
  have lu := lenb u
  have lv := lenb v
  refine r_seq (r_mono (incr_spec (v := f u + (nbr (es.take m) u).length) (y := f u + (nbr (es.take m) u).length + 1)
    udr u52 u10 (d4 u hu) hdg1 rfl (by omega)) ?_)
  rintro k3 τ5 ⟨hk3, g5, o5⟩
  have d5 : Arr τ5 dg n (update (fun w => f w + (nbr (es.take m) w).length) u
      (f u + (nbr (es.take m) u).length + 1)) := by
    intro i hi
    by_cases e : i = u
    · subst e; rw [update_self]; exact g5
    · rw [update_of_ne e, o5 _ (by omega) (by omega) (by omega)]; exact d4 i hi
  have g5v : τ5 (dg + v) = ((update (fun w => f w + (nbr (es.take m) w).length) u
      (f u + (nbr (es.take m) u).length + 1) v : ℕ) : ℤ) := d5 v hv
  have w5 : update (fun w => f w + (nbr (es.take m) w).length) u
      (f u + (nbr (es.take m) u).length + 1) v ≤ free + 2 * m + 1 := by
    rw [update_apply]; split <;> omega
  refine r_seq (r_mono (incr_spec (y := update (fun w => f w + (nbr (es.take m) w).length) u
      (f u + (nbr (es.take m) u).length + 1) v + 1)
    (by rw [o5 dr (by omega) (by omega) (by omega)]; exact udr)
    (by rw [o5 53 (by omega) (by omega) (by omega)]; exact u53)
    (by rw [o5 10 (by omega) (by omega) (by omega)]; exact u10) g5v hdg1 rfl (by omega)) ?_)
  rintro k4 τ6 ⟨hk4, g6, o6⟩
  have o56 : ∀ a, a ≠ 54 → a ≠ 55 → a ≠ dg + u → a ≠ dg + v → τ6 a = τ4 a := by
    intro a h1 h2 h3 h4
    rw [o6 a h1 h2 h4, o5 a h1 h2 h3]
  have t51 : τ6 51 = (m : ℤ) := by
    rw [o56 51 (by omega) (by omega) (by omega) (by omega),
      o4 51 (by omega) (by omega) (by omega) (by omega) (by omega), o3 51 (by omega) (by omega),
      o2 51 (by omega) (by omega) (by omega) (by omega) (by omega),
      o1 51 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h51
  have t610 : τ6 10 = ((1 : ℕ) : ℤ) := by
    rw [o56 10 (by omega) (by omega) (by omega) (by omega)]; exact u10
  refine r_addN m 1 t51 t610 (by omega) ?_
  have etake : es.take (m + 1) = es.take m ++ [(u, v)] := by
    rw [List.take_succ_eq_append_getElem hm, huv]
  have fin : ∀ a, a ≠ 51 → update τ6 51 ((m + 1 : ℕ) : ℤ) a = τ6 a := fun a ha =>
    update_of_ne ha _ _
  refine ⟨by omega, ⟨?_, ?_, ?_, ?_, ?_⟩, by rw [update_self], ?_⟩
  · rw [etake, nbrFrom_snoc]
    have : addEdge (nbrFrom g (es.take m)) u v =
        update (update (nbrFrom g (es.take m)) u (v :: nbrFrom g (es.take m) u)) v
          (u :: update (nbrFrom g (es.take m)) u (v :: nbrFrom g (es.take m) u) v) := rfl
    rw [this, show free + 4 * (m + 1) = free + 4 * m + 2 + 2 by omega]
    refine l4.frame (fun x h1 h2 => ?_) (fun x h1 h2 => ?_)
    · rw [fin x (by omega), o56 x (by omega) (by omega) (by omega) (by omega)]
    · rw [fin x (by omega), o56 x (by omega) (by omega) (by omega) (by omega)]
  · have : (fun w => f w + (nbr (es.take (m + 1)) w).length) =
        update (update (fun w => f w + (nbr (es.take m) w).length) u
          (f u + (nbr (es.take m) u).length + 1)) v
          (update (fun w => f w + (nbr (es.take m) w).length) u
            (f u + (nbr (es.take m) u).length + 1) v + 1) := by
      funext w
      rw [etake, nbr_snoc_length]
      by_cases h1 : w = v
      · subst h1
        by_cases h2 : w = u
        · subst h2; simp only [update_self, if_true]; omega
        · simp only [update_self, update_of_ne h2, if_true, if_neg h2]; omega
      · by_cases h2 : w = u
        · subst h2; simp only [update_of_ne h1, update_self, if_true, if_neg h1]; omega
        · simp only [update_of_ne h1, update_of_ne h2, if_neg h1, if_neg h2]; omega
    rw [this]
    intro i hi
    rw [fin _ (by omega)]
    by_cases e : i = v
    · subst e; rw [update_self]; exact g6
    · rw [update_of_ne e, o6 _ (by omega) (by omega) (by omega)]; exact d5 i hi
  · rw [fin _ (by omega), o56 34 (by omega) (by omega) (by omega) (by omega), f4]
    congr 1
  · rw [fin _ (by omega), o56 50 (by omega) (by omega) (by omega) (by omega), r4 _ (by omega), a50]
  · intro a h1 h2 h3 h4 h5
    rw [fin a (by omega), o56 a (by omega) (by omega) (by omega) (by omega),
      q4 a h5 h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.frame a h1 h2 h3 h4 h5
  · rw [fin _ (by omega), o56 cr (by omega) (by omega) (by omega) (by omega),
      o4 cr (by omega) (by omega) (by omega) (by omega) (by omega), o3 cr (by omega) (by omega),
      o2 cr (by omega) (by omega) (by omega) (by omega) (by omega),
      o1 cr (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hcr

end MinDegST.Enc
end

theorem solution : type_of% @MinDegST.Chains.chk_build_spec := @MinDegST.Chains.chk_build_spec
