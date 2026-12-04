-- Prove2me | solution 1 for MinDegST.Chains.regions_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T23:17:44.065158+00:00
-- url     : https://prove2.me/submissions/07738f4f-c99e-46ac-aac3-75fc678c9e2d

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

theorem Arr.frame {σ σ' : Regs} {a len : ℕ} {f : ℕ → ℕ} (h : Arr σ a len f)
    (e : ∀ x, a ≤ x → x < a + len → σ' x = σ x) : Arr σ' a len f := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

theorem Seg.frame {σ σ' : Regs} {a : ℕ} {l : List ℕ} (h : Seg σ a l)
    (e : ∀ x, a ≤ x → x < a + l.length → σ' x = σ x) : Seg σ' a l := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

theorem famEnc_split (rg : List (List ℕ)) (j : ℕ) (hj : j < rg.length) :
    famEnc rg = (rg.length :: (rg.take j).flatMap fun S => S.length :: S) ++
      (rg[j]).length :: (rg[j] ++ (rg.drop (j + 1)).flatMap fun S => S.length :: S) := by
  unfold famEnc
  rw [List.cons_append]
  congr 1
  conv_lhs => rw [← List.take_append_drop j rg, List.drop_eq_getElem_cons hj]
  rw [List.flatMap_append, List.flatMap_cons, List.cons_append]

theorem off_succ (rg : List (List ℕ)) (j : ℕ) (hj : j < rg.length) :
    off rg (j + 1) = off rg j + 1 + (rg[j]).length := by
  unfold off
  rw [List.take_succ_eq_append_getElem hj, List.flatMap_append]
  simp [add_assoc, add_comm]
  omega

theorem off_le (rg : List (List ℕ)) (j : ℕ) : off rg j ≤ (famEnc rg).length := by
  unfold off famEnc
  have h : rg.flatMap (fun S => S.length :: S) =
      (rg.take j).flatMap (fun S => S.length :: S) ++ (rg.drop j).flatMap (fun S => S.length :: S) := by
    rw [← List.flatMap_append, List.take_append_drop]
  conv_rhs => rw [h]
  simp only [List.length_cons, List.length_append]
  omega

theorem off_length (rg : List (List ℕ)) : off rg rg.length = (famEnc rg).length := by
  simp [off, famEnc, add_comm]

theorem fam_len_cell {σ : Regs} {fa : ℕ} {rg : List (List ℕ)} (h : Seg σ fa (famEnc rg)) (j : ℕ)
    (hj : j < rg.length) : Seg σ (fa + off rg j) ((rg[j]).length :: rg[j]) := by
  intro i hi
  have e := famEnc_split rg j hj
  have hlen : off rg j + i < (famEnc rg).length := by
    have h1 := off_le rg (j + 1)
    rw [off_succ rg j hj] at h1
    simp only [List.length_cons] at hi
    omega
  rw [Nat.add_assoc, h _ hlen]
  have : (famEnc rg)[off rg j + i]? = ((rg[j]).length :: rg[j])[i]? := by
    rw [e, List.getElem?_append_right (by simp [off, add_comm])]
    have : off rg j + i - (rg.length :: (rg.take j).flatMap fun S => S.length :: S).length = i := by
      simp [off, add_comm]
    rw [this, ← List.cons_append, List.getElem?_append_left hi]
  rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hi] at this
  rw [Option.some.inj this]

end MinDegST.Enc
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

structure RInv (n H fa : ℕ) (rg : List (List ℕ)) (σ0 : Regs) (j : ℕ) (reg : ℕ → ℕ) (σ : Regs) :
    Prop where
  arr : Arr σ (H + n) n reg
  of_mem : ∀ i < j, ∀ h : i < rg.length, ∀ v ∈ rg[i], reg v = i + 1
  to_mem : ∀ v, reg v ≠ 0 → ∃ i < j, ∃ h : i < rg.length, reg v = i + 1 ∧ v ∈ rg[i]
  rs : ∀ i < j, σ (H + 5 * n + i) = ((fa + off rg i : ℕ) : ℤ)
  r61 : σ 61 = ((fa + off rg j : ℕ) : ℤ)
  frame : ∀ a, (a < 60 ∨ 69 ≤ a) → (a < H + n ∨ H + 2 * n ≤ a) →
    (a < H + 5 * n ∨ H + 6 * n ≤ a) → σ a = σ0 a

theorem members_spec {V n H a c : ℕ} {σ : Regs} {S : List ℕ} {reg : ℕ → ℕ}
    (h10 : σ 10 = ((1 : ℕ) : ℤ)) (h21 : σ 21 = ((H + n : ℕ) : ℤ)) (h66 : σ 66 = (c : ℤ))
    (h61 : σ 61 = (a : ℤ)) (h64 : σ 64 = (S.length : ℤ)) (h65 : σ 65 = 0)
    (hS : Seg σ a S) (hlt : ∀ v ∈ S, v < n) (harr : Arr σ (H + n) n reg)
    (hH : 100 ≤ H) (haH : a + S.length ≤ H) (haa : 100 ≤ a) (hV : H + 3 * n + S.length + 10 ≤ V) :
    Runs V (.whilelt 65 64 memberBody) σ (fun t σ' => t ≤ S.length * 7 + 1 ∧
      Arr σ' (H + n) n (fun v => if v ∈ S then c else reg v) ∧
      σ' 61 = ((a + S.length : ℕ) : ℤ) ∧
      (∀ x, x ≠ 61 → x ≠ 65 → x ≠ 67 → x ≠ 68 → (x < H + n ∨ H + 2 * n ≤ x) → σ' x = σ x)) := by
  refine r_count (N := S.length) (c := 5) (fun m τ =>
    Arr τ (H + n) n (fun v => if v ∈ S.take m then c else reg v) ∧
    τ 61 = ((a + m : ℕ) : ℤ) ∧
    (∀ x, x ≠ 61 → x ≠ 65 → x ≠ 67 → x ≠ 68 → (x < H + n ∨ H + 2 * n ≤ x) → τ x = σ x))
    ⟨by simpa using harr, by simpa using h61, fun _ _ _ _ _ _ => rfl⟩ h65 h64 ?_ ?_
  swap
  · intro k σ' hk h _ _
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.take_length] at h1
    exact ⟨hk, h1, h2, h3⟩
  rintro m hm τ ⟨h1, h2, h3⟩ h65' h64'
  have reg_ : ∀ x, x < 100 → x ≠ 61 → x ≠ 65 → x ≠ 67 → x ≠ 68 → τ x = σ x :=
    fun x hx a1 a2 a3 a4 => h3 x a1 a2 a3 a4 (by omega)
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by
    rw [reg_ 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10
  have t21 : τ 21 = ((H + n : ℕ) : ℤ) := by
    rw [reg_ 21 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h21
  have t66 : τ 66 = (c : ℤ) := by
    rw [reg_ 66 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h66
  obtain ⟨v, hv⟩ : ∃ v, S[m] = v := ⟨_, rfl⟩
  have vn : v < n := hlt v (hv ▸ List.getElem_mem hm)
  have c1 : τ (a + m) = (v : ℤ) := by
    rw [h3 _ (by omega) (by omega) (by omega) (by omega) (by omega), hS m hm, hv]
  unfold memberBody
  refine r_seq (r_loadN (a + m) (v : ℤ) h2 c1 ?_)
  refine r_seq (r_addN (H + n) v (by simp (disch := omega) only [update_of_ne, t21])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_storeN (H + n + v) (c : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, t66]) ?_)
  refine r_seq (r_addN (a + m) 1 (by simp (disch := omega) only [update_of_ne, h2])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_addN m 1 (by simp (disch := omega) only [update_of_ne, h65'])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_
  refine ⟨le_rfl, ⟨?_, ?_, ?_⟩, by rw [update_self], by
    simp (disch := omega) only [update_of_ne, h64']⟩
  · intro i hi
    simp (disch := omega) only [update_of_ne]
    rw [List.take_succ_eq_append_getElem hm, hv]
    by_cases e : i = v
    · subst e
      rw [update_self]; simp
    · rw [update_of_ne (by omega)]
      simp (disch := omega) only [update_of_ne]
      rw [h1 i hi]
      simp [e]
  · simp (disch := omega) only [update_of_ne, update_self]
    congr 1
  · intro x a1 a2 a3 a4 a5
    rw [update_of_ne a2, update_of_ne a1, update_of_ne (by omega), update_of_ne a4, update_of_ne a3]
    exact h3 x a1 a2 a3 a4 a5

theorem _root_.MinDegST.Chains.chk_regions_spec {V n H fa : ℕ} {σ : Regs} {rg : List (List ℕ)}
    (h10 : σ 10 = ((1 : ℕ) : ℤ)) (h21 : σ 21 = ((H + n : ℕ) : ℤ))
    (h25 : σ 25 = ((H + 5 * n : ℕ) : ℤ)) (h36 : σ 36 = (fa : ℤ))
    (hfam : Seg σ fa (famEnc rg)) (hlt : ∀ S ∈ rg, ∀ v ∈ S, v < n)
    (hdis : ∀ i j (hi : i < rg.length) (hj : j < rg.length) v, v ∈ rg[i] → v ∈ rg[j] → i = j)
    (hq : rg.length ≤ n)
    (hzero : Arr σ (H + n) n (fun _ => 0))
    (hH : 100 ≤ H) (hfaH : fa + (famEnc rg).length ≤ H) (hfa : 100 ≤ fa)
    (hV : H + 6 * n + (famEnc rg).length + 10 ≤ V) :
    Runs V regions σ (fun t σ' => t ≤ 20 * (famEnc rg).length + 10 ∧
      (∃ reg, RegCode rg reg ∧ Arr σ' (H + n) n reg) ∧
      (∀ i < rg.length, σ' (H + 5 * n + i) = ((fa + off rg i : ℕ) : ℤ)) ∧
      σ' 61 = ((fa + (famEnc rg).length : ℕ) : ℤ) ∧
      (∀ a, (a < 60 ∨ 69 ≤ a) → (a < H + n ∨ H + 2 * n ≤ a) →
        (a < H + 5 * n ∨ H + 6 * n ≤ a) → σ' a = σ a)) := by
  have hflen : rg.length < (famEnc rg).length := by
    unfold famEnc
    rw [List.length_cons, List.length_flatMap]
    have : ∀ l : List (List ℕ), l.length ≤ (l.map fun S => (S.length :: S).length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
        omega
    have := this rg
    omega
  have hq0 : σ fa = (rg.length : ℤ) := by
    have h := hfam 0 (by omega)
    simpa [famEnc] using h
  unfold regions
  refine r_seq (r_loadN fa (rg.length : ℤ) h36 hq0 ?_)
  refine r_seq (r_addN fa 1 (by simp (disch := omega) only [update_of_ne, h36])
    (by simp (disch := omega) only [update_of_ne, h10]) (by omega) ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  set σ1 := update (update (update σ 60 (rg.length : ℤ)) 61 ((fa + 1 : ℕ) : ℤ)) 62 ((0 : ℕ) : ℤ)
    with hσ1
  have o1 : ∀ a, a ≠ 60 → a ≠ 61 → a ≠ 62 → σ1 a = σ a := fun a a1 a2 a3 => by
    rw [hσ1, update_of_ne a3, update_of_ne a2, update_of_ne a1]
  have base : ∃ reg, RInv n H fa rg σ 0 reg σ1 := by
    refine ⟨fun _ => 0, ?_, fun i hi => absurd hi (Nat.not_lt_zero i), fun v hv => absurd rfl hv,
      fun i hi => absurd hi (Nat.not_lt_zero i), ?_, fun a h1 _ _ => o1 a (by omega) (by omega)
      (by omega)⟩
    · exact hzero.frame (fun x h1 h2 => o1 x (by omega) (by omega) (by omega))
    · rw [hσ1, update_of_ne (by omega), update_self]
      simp [off]
  have s60 : σ1 60 = (rg.length : ℤ) := by
    rw [hσ1, update_of_ne (by omega), update_of_ne (by omega), update_self]
  have s62 : σ1 62 = 0 := by rw [hσ1, update_self]; rfl
  -- the outer loop, amortized by the length of the encoding still to be read
  refine r_while (fun τ => ∃ j ≤ rg.length, (∃ reg, RInv n H fa rg σ j reg τ) ∧
      τ 62 = (j : ℤ) ∧ τ 60 = (rg.length : ℤ))
    (fun τ => 18 * ((famEnc rg).length - off rg (τ 62).toNat))
    ⟨0, Nat.zero_le _, base, by simpa using s62, s60⟩ ?_ ?_
  swap
  · rintro k τ ⟨j, hj, ⟨reg, h⟩, h62, h60⟩ hnlt hk
    have ej : j = rg.length := by
      rw [h62, h60] at hnlt
      have : ¬ j < rg.length := by exact_mod_cast hnlt
      omega
    subst ej
    refine ⟨?_, ⟨reg, ⟨fun i hi v hv => h.of_mem i hi hi v hv, fun v hv => ?_⟩, h.arr⟩, h.rs, ?_,
      h.frame⟩
    · simp only [s62, Int.toNat_zero] at hk
      omega
    · obtain ⟨i, _, hi, e, hm⟩ := h.to_mem v hv
      exact ⟨i, hi, e, hm⟩
    · rw [h.r61, off_length]
  rintro τ ⟨j, hj, ⟨reg, h⟩, h62, h60⟩ hlt'
  have jl : j < rg.length := by
    rw [h62, h60] at hlt'; exact_mod_cast hlt'
  have reg_ : ∀ x, x < 60 → τ x = σ x := fun x hx =>
    h.frame x (by omega) (by omega) (by omega)
  have t10 : τ 10 = ((1 : ℕ) : ℤ) := by rw [reg_ 10 (by omega)]; exact h10
  have t21 : τ 21 = ((H + n : ℕ) : ℤ) := by rw [reg_ 21 (by omega)]; exact h21
  have t25 : τ 25 = ((H + 5 * n : ℕ) : ℤ) := by rw [reg_ 25 (by omega)]; exact h25
  have cell := fam_len_cell hfam j jl
  have hend : off rg (j + 1) ≤ (famEnc rg).length := off_le _ _
  rw [off_succ rg j jl] at hend
  have inp : ∀ x, fa ≤ x → x < fa + (famEnc rg).length → 69 ≤ x → τ x = σ x := fun x h1 h2 h3 =>
    h.frame x (by omega) (by omega) (by omega)
  have lencell : τ (fa + off rg j) = ((rg[j]).length : ℤ) := by
    rw [inp _ (by omega) (by omega) (by omega)]
    have := cell 0 (by simp)
    first
      | exact Nat.lt_of_succ_le (by simpa [-Nat.add_one_le_iff] using this)
      | simpa using this
  have Sin : Seg τ (fa + off rg j + 1) rg[j] := by
    intro i hi
    rw [inp _ (by omega) (by omega) (by omega)]
    have := cell (i + 1) (by simpa using hi)
    rw [Nat.add_assoc (fa + off rg j), Nat.add_comm 1 i]
    first
      | exact Nat.lt_of_succ_le (by simpa [-Nat.add_one_le_iff] using this)
      | simpa using this
  unfold regionBody
  refine r_seq (r_addN (H + 5 * n) j t25 h62 (by omega) ?_)
  refine r_seq (r_storeN (H + 5 * n + j) ((fa + off rg j : ℕ) : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h.r61]) ?_)
  refine r_seq (r_loadN (fa + off rg j) ((rg[j]).length : ℤ)
    (by simp (disch := omega) only [update_of_ne, h.r61])
    (by simp (disch := omega) only [update_of_ne, lencell]) ?_)
  refine r_seq (r_addN (fa + off rg j) 1 (by simp (disch := omega) only [update_of_ne, h.r61])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  refine r_seq (r_constN 0 (by omega) ?_)
  refine r_seq (r_addN j 1 (by simp (disch := omega) only [update_of_ne, h62])
    (by simp (disch := omega) only [update_of_ne, t10]) (by omega) ?_)
  set τ1 := update (update (update (update (update (update τ 63 ((H + 5 * n + j : ℕ) : ℤ))
    (H + 5 * n + j) ((fa + off rg j : ℕ) : ℤ)) 64 ((rg[j]).length : ℤ)) 61
    ((fa + off rg j + 1 : ℕ) : ℤ)) 65 ((0 : ℕ) : ℤ)) 66 ((j + 1 : ℕ) : ℤ) with hτ1
  have p1 : ∀ a, a ≠ 61 → a ≠ 63 → a ≠ 64 → a ≠ 65 → a ≠ 66 → a ≠ H + 5 * n + j →
      τ1 a = τ a := by
    intro a a1 a2 a3 a4 a5 a6
    rw [hτ1]
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4,
      update_of_ne a5, update_of_ne a6]
  have p61 : τ1 61 = ((fa + off rg j + 1 : ℕ) : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have p64 : τ1 64 = ((rg[j]).length : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have p65 : τ1 65 = 0 := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]; rfl
  have p66 : τ1 66 = ((j + 1 : ℕ) : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  have p62 : τ1 62 = (j : ℤ) := by
    rw [p1 62 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h62
  have prs : τ1 (H + 5 * n + j) = ((fa + off rg j : ℕ) : ℤ) := by
    rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
  clear_value τ1
  have hSlt : ∀ v ∈ rg[j], v < n := hlt _ (List.getElem_mem jl)
  refine r_seq (r_mono (members_spec (reg := reg) (H := H) (n := n)
    (by rw [p1 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t10)
    (by rw [p1 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t21)
    p66 p61 p64 p65
    (Sin.frame (fun x h1 h2 => p1 x (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)))
    hSlt
    (h.arr.frame (fun x h1 h2 => p1 x (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)))
    hH (by omega) (by omega) (by omega)) ?_)
  rintro k τ2 ⟨hk, m1, m2, m3⟩
  have q62 : τ2 62 = (j : ℤ) := by
    rw [m3 62 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact p62
  have q10 : τ2 10 = ((1 : ℕ) : ℤ) := by
    rw [m3 10 (by omega) (by omega) (by omega) (by omega) (by omega),
      p1 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t10
  refine r_addN j 1 q62 q10 (by omega) ?_
  have fin : ∀ a, a ≠ 62 → update τ2 62 ((j + 1 : ℕ) : ℤ) a = τ2 a := fun a ha => update_of_ne ha _ _
  have e62 : (update τ2 62 ((j + 1 : ℕ) : ℤ) 62).toNat = j + 1 := by
    rw [update_self, Int.toNat_natCast]
  refine ⟨⟨j + 1, by omega, ⟨fun v => if v ∈ rg[j] then j + 1 else reg v, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by rw [update_self], ?_⟩, ?_⟩
  · exact m1.frame (fun x h1 h2 => fin x (by omega))
  · intro i hi hil v hv
    split_ifs with hm
    · have := hdis i j hil jl v hv hm
      omega
    · have : i ≠ j := fun e => hm (by subst e; exact hv)
      exact h.of_mem i (by omega) hil v hv
  · intro v hv
    split_ifs with hm
    · exact ⟨j, by omega, jl, rfl, hm⟩
    · rw [if_neg hm] at hv
      obtain ⟨i, hi, rest⟩ := h.to_mem v hv
      exact ⟨i, by omega, rest⟩
  · intro i hi
    rw [fin _ (by omega), m3 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    by_cases e : i = j
    · subst e; exact prs
    · rw [p1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact h.rs i (by omega)
  · rw [fin _ (by omega), m2, off_succ rg j jl]
    congr 1
    omega
  · intro a a1 a2 a3
    rw [fin a (by omega), m3 a (by omega) (by omega) (by omega) (by omega) a2,
      p1 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.frame a a1 a2 a3
  · rw [fin _ (by omega), m3 60 (by omega) (by omega) (by omega) (by omega) (by omega),
      p1 60 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h60
  · simp only [e62, h62, Int.toNat_natCast]
    rw [off_succ rg j jl]
    omega

end MinDegST.Enc
end

theorem solution : type_of% @MinDegST.Chains.chk_regions_spec := @MinDegST.Chains.chk_regions_spec
