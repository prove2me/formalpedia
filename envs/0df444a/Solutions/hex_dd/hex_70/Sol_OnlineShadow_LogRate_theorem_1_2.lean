-- Prove2me | solution 1 for OnlineShadow.LogRate.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:52:26.803912+00:00
-- url     : https://prove2.me/submissions/f26c4400-cd7d-4fbf-84d7-531836a7d57d

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_33.hex_06.Def_OnlineShadow_LogRate_alg1Prob
import Definitions.hex_78.hex_d5.Def_OnlineShadow_LogRate_alg1Bad
import Definitions.hex_ab.hex_d5.Def_OnlineShadow_LogRate_softKraus
import Definitions.hex_ec.hex_2c.Def_OnlineShadow_LogRate_energy
import Definitions.hex_8d.hex_0c.Def_OnlineShadow_LogRate_marginal
import Definitions.hex_17.hex_00.Def_ShadowTomography_UpperBound_tensorPow
import Theorems.hex_e4.hex_9c.Thm_OnlineShadow_LogRate_lemma_4_5
import Theorems.hex_66.hex_13.Thm_OnlineShadow_LogRate_corollary_4_6
import Definitions.hex_1c.hex_8e.Def_OnlineShadow_LogRate_successProb
import Theorems.hex_73.hex_5f.Thm_OnlineShadow_LogRate_lemma_4_4

set_option autoImplicit false

namespace L47C

/-- flp bit `j` of an outcome string -/
def flp {N : ℕ} (j : ℕ) (ω : Fin N → Bool) : Fin N → Bool := fun i => if i.val = j then !ω i else ω i

lemma flip_flip {N : ℕ} (j : ℕ) (ω : Fin N → Bool) : flp j (flp j ω) = ω := by
  funext i; unfold flp; split_ifs <;> simp

/-- the flp is a bijection -/
lemma sum_flip {N : ℕ} (j : ℕ) (f : (Fin N → Bool) → ℝ) : ∑ ω, f (flp j ω) = ∑ ω, f ω := by
  let e : (Fin N → Bool) ≃ (Fin N → Bool) := ⟨flp j, flp j, flip_flip j, flip_flip j⟩
  exact Equiv.sum_comp e f

/-- marginalisation over the later bits -/
lemma marg {N : ℕ} (T : ℕ → (Fin N → Bool) → ℝ)
    (hc : ∀ j < N, ∀ ω, T (j + 1) ω + T (j + 1) (flp j ω) = T j ω)
    (g : (Fin N → Bool) → ℝ) (l0 : ℕ) (hg : ∀ l, l0 ≤ l → ∀ ω, g (flp l ω) = g ω) :
    ∀ k, l0 + k ≤ N → ∑ ω, g ω * T (l0 + k) ω = (1 / 2 : ℝ) ^ k * ∑ ω, g ω * T l0 ω := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hs : ∑ ω, g ω * T (l0 + k + 1) ω = ∑ ω, g ω * T (l0 + k + 1) (flp (l0 + k) ω) := by
      rw [← sum_flip (l0 + k) (fun ω => g ω * T (l0 + k + 1) ω)]
      apply Finset.sum_congr rfl; intro ω _
      rw [hg (l0 + k) (by omega) ω]
    have h2 : ∑ ω, g ω * T (l0 + (k + 1)) ω = (1 / 2) * ∑ ω, g ω * T (l0 + k) ω := by
      rw [show l0 + (k + 1) = l0 + k + 1 by omega]
      have : ∑ ω, g ω * T (l0 + k) ω = ∑ ω, g ω * T (l0 + k + 1) ω +
          ∑ ω, g ω * T (l0 + k + 1) (flp (l0 + k) ω) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro ω _
        rw [← mul_add, hc (l0 + k) (by omega) ω]
      rw [this, ← hs]; ring
    rw [h2, h1, pow_succ]; ring

/-- **Potential-function lemma** (abstract form of the tree argument in the proof of Lemma 4.7). -/
theorem potential {N : ℕ} (Φ T : ℕ → (Fin N → Bool) → ℝ) (fb : ℕ → (Fin N → Bool) → Prop)
    [∀ j ω, Decidable (fb j ω)]
    (hnode : ∀ j < N, ∀ ω, Φ (j + 1) ω + Φ (j + 1) (flp j ω) +
      (if fb j ω then T (j + 1) ω else 0) + (if fb j (flp j ω) then T (j + 1) (flp j ω) else 0) ≤ Φ j ω)
    (hc : ∀ j < N, ∀ ω, T (j + 1) ω + T (j + 1) (flp j ω) = T j ω)
    (hfb : ∀ j l, j < l → ∀ ω, (fb j (flp l ω) ↔ fb j ω))
    (hN : ∀ ω, 0 ≤ Φ N ω) :
    ∑ ω, ∑ j ∈ Finset.range N, (if fb j ω then T N ω else 0) ≤ (1 / 2 : ℝ) ^ N * ∑ ω, Φ 0 ω := by
  -- bad mass at step j
  set B : ℕ → ℝ := fun j => ∑ ω, (if fb j ω then T (j + 1) ω else 0) with hB
  set S : ℕ → ℝ := fun j => ∑ ω, Φ j ω with hS
  have hstep : ∀ j < N, 2 * S (j + 1) + 2 * B j ≤ S j := by
    intro j hj
    have := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hnode j hj ω)
    simp only [Finset.sum_add_distrib] at this
    rw [sum_flip j (fun ω => Φ (j + 1) ω),
      sum_flip j (fun ω => if fb j ω then T (j + 1) ω else 0)] at this
    simp only [hS, hB]; linarith
  -- telescoping
  have htel : ∀ j ≤ N, ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (N - i - 1) * B i +
      (1 / 2 : ℝ) ^ (N - j) * S j ≤ (1 / 2 : ℝ) ^ N * S 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep j (by omega)
      rw [Finset.sum_range_succ]
      have hp : (1 / 2 : ℝ) ^ (N - j) = (1 / 2) * (1 / 2 : ℝ) ^ (N - j - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hq : N - (j + 1) = N - j - 1 := by omega
      rw [hq]
      rw [hp] at h1
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - j - 1) := by positivity
      nlinarith
  have hfin := htel N le_rfl
  have hSN : 0 ≤ S N := Finset.sum_nonneg (fun ω _ => hN ω)
  simp only [Nat.sub_self, pow_zero, one_mul] at hfin
  -- the bad mass identity
  have hmass : ∀ j < N, ∑ ω, (if fb j ω then T N ω else 0) = (1 / 2 : ℝ) ^ (N - j - 1) * B j := by
    intro j hj
    have := marg T hc (fun ω => if fb j ω then (1 : ℝ) else 0) (j + 1)
      (fun l hl ω => by simp only [hfb j l (by omega) ω]) (N - (j + 1)) (by omega)
    rw [show j + 1 + (N - (j + 1)) = N by omega] at this
    simp only [ite_mul, one_mul, zero_mul] at this
    rw [this, hB]; congr 1
  rw [Finset.sum_comm]
  calc ∑ j ∈ Finset.range N, ∑ ω, (if fb j ω then T N ω else 0)
      = ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (N - j - 1) * B j :=
        Finset.sum_congr rfl (fun j hj => hmass j (Finset.mem_range.mp hj))
    _ ≤ (1 / 2 : ℝ) ^ N * S 0 := by linarith

end L47C


open scoped ComplexOrder
open OnlineShadow.LogRate

set_option autoImplicit false

namespace L47

variable {d n : ℕ}

/-- observable/threshold of a step -/
def oT (s : Alg1Step d) : Matrix (Fin d) (Fin d) ℂ × ℝ := (s.obs, s.thr)

def AgreeBelow {N : ℕ} (ω ω' : Fin N → Bool) (k : ℕ) : Prop := ∀ i < k, alg1Bit ω i = alg1Bit ω' i

lemma AgreeBelow.symm {N : ℕ} {ω ω' : Fin N → Bool} {k : ℕ} (h : AgreeBelow ω ω' k) :
    AgreeBelow ω' ω k := fun i hi => (h i hi).symm

/-- product of the Kraus operators of a list of steps (latest on the left) -/
noncomputable def prodSteps (ε lam : ℝ) (l : List (Alg1Step d)) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  l.foldl (fun acc s => softKraus n ε lam s.thr s.obs s.flag * acc) 1

lemma prodSteps_append (ε lam : ℝ) (l : List (Alg1Step d)) (s : Alg1Step d) :
    prodSteps (n := n) ε lam (l ++ [s]) = softKraus n ε lam s.thr s.obs s.flag * prodSteps ε lam l := by
  simp [prodSteps, List.foldl_append]

/-- structural invariant of a run state -/
structure Inv1 (ε lam : ℝ) {N : ℕ} (ω : Fin N → Bool) (st : Alg1State d n) : Prop where
  len : st.steps.length = st.ptr
  flag : ∀ i (h : i < st.steps.length), (st.steps[i]).flag = alg1Bit ω i
  kraus : st.kraus = prodSteps ε lam st.steps

structure GoodF (ε lam : ℝ) {N : ℕ} {α : Type} (F : (Fin N → Bool) → Alg1State d n → Alg1State d n × α) :
    Prop where
  inv : ∀ ω st, Inv1 ε lam ω st → Inv1 ε lam ω (F ω st).1
  app : ∀ ω st, ∃ l, (F ω st).1.steps = st.steps ++ l ∧ (F ω st).1.ptr = st.ptr + l.length
  loc : ∀ ω ω' st k, AgreeBelow ω ω' k → (F ω st).1.ptr ≤ k → F ω' st = F ω st
  cross : ∀ ω ω' st k, AgreeBelow ω ω' k → st.ptr ≤ k → k < (F ω st).1.ptr →
    st.steps.length = st.ptr → ((F ω' st).1.steps[k]?).map oT = ((F ω st).1.steps[k]?).map oT

lemma GoodF.ptr_le {ε lam : ℝ} {N : ℕ} {α : Type} {F : (Fin N → Bool) → Alg1State d n → Alg1State d n × α}
    (hF : GoodF ε lam F) (ω : Fin N → Bool) (st : Alg1State d n) : st.ptr ≤ (F ω st).1.ptr := by
  obtain ⟨l, -, h⟩ := hF.app ω st; omega

lemma GoodF.len {ε lam : ℝ} {N : ℕ} {α : Type} {F : (Fin N → Bool) → Alg1State d n → Alg1State d n × α}
    (hF : GoodF ε lam F) (ω : Fin N → Bool) (st : Alg1State d n) (h : st.steps.length = st.ptr) :
    (F ω st).1.steps.length = (F ω st).1.ptr := by
  obtain ⟨l, h1, h2⟩ := hF.app ω st; rw [h1, h2, List.length_append, h]

theorem GoodF.bind {ε lam : ℝ} {N : ℕ} {α β : Type} {F : (Fin N → Bool) → Alg1State d n → Alg1State d n × α}
    {G : Alg1State d n → α → (Fin N → Bool) → Alg1State d n → Alg1State d n × β}
    (hF : GoodF ε lam F) (hG : ∀ s a, GoodF ε lam (G s a)) :
    GoodF ε lam (fun ω st => G st (F ω st).2 ω (F ω st).1) where
  inv := fun ω st h => (hG st (F ω st).2).inv ω (F ω st).1 (hF.inv ω st h)
  app := by
    intro ω st
    obtain ⟨l1, h1, h1'⟩ := hF.app ω st
    obtain ⟨l2, h2, h2'⟩ := (hG st (F ω st).2).app ω (F ω st).1
    refine ⟨l1 ++ l2, ?_, ?_⟩
    · simp only [h2, h1, List.append_assoc]
    · simp only [h2', h1', List.length_append]; omega
  loc := by
    intro ω ω' st k hag hk
    have hk1 : (F ω st).1.ptr ≤ k :=
      le_trans ((hG st (F ω st).2).ptr_le ω (F ω st).1) hk
    have e1 := hF.loc ω ω' st k hag hk1
    show G st (F ω' st).2 ω' (F ω' st).1 = G st (F ω st).2 ω (F ω st).1
    rw [e1]
    exact (hG st (F ω st).2).loc ω ω' (F ω st).1 k hag hk
  cross := by
    intro ω ω' st k hag hst hk hlen
    show ((G st (F ω' st).2 ω' (F ω' st).1).1.steps[k]?).map oT =
      ((G st (F ω st).2 ω (F ω st).1).1.steps[k]?).map oT
    by_cases hk1 : (F ω st).1.ptr ≤ k
    · have e1 := hF.loc ω ω' st k hag hk1
      rw [e1]
      exact (hG st (F ω st).2).cross ω ω' (F ω st).1 k hag hk1 hk (hF.len ω st hlen)
    · push Not at hk1
      have hk1' : k < (F ω' st).1.ptr := by
        by_contra hc; push Not at hc
        have := hF.loc ω' ω st k hag.symm hc
        rw [← this] at hc; omega
      have hc := hF.cross ω ω' st k hag hst hk1 hlen
      obtain ⟨l2, h2, -⟩ := (hG st (F ω st).2).app ω (F ω st).1
      obtain ⟨l2', h2b, -⟩ := (hG st (F ω' st).2).app ω' (F ω' st).1
      rw [h2, h2b]
      have hlen1 : k < (F ω st).1.steps.length := by rw [hF.len ω st hlen]; exact hk1
      have hlen1' : k < (F ω' st).1.steps.length := by rw [hF.len ω' st hlen]; exact hk1'
      rw [List.getElem?_append_left hlen1, List.getElem?_append_left hlen1']
      exact hc

theorem GoodF.pure {ε lam : ℝ} {N : ℕ} {α : Type} (f : Alg1State d n → Alg1State d n × α)
    (hs : ∀ st, (f st).1.steps = st.steps) (hp : ∀ st, (f st).1.ptr = st.ptr)
    (hk : ∀ st, (f st).1.kraus = st.kraus) :
    GoodF ε lam (N := N) (fun _ st => f st) where
  inv := fun ω st h => ⟨by rw [hs, hp]; exact h.len, by rw [hs]; exact h.flag, by rw [hk, hs]; exact h.kraus⟩
  app := fun ω st => ⟨[], by simp [hs], by simp [hp]⟩
  loc := fun ω ω' st k _ _ => rfl
  cross := fun ω ω' st k _ h1 h2 _ => rfl

theorem GoodF.ite {ε lam : ℝ} {N : ℕ} {α : Type} (c : Alg1State d n → Prop) [DecidablePred c]
    {F G : (Fin N → Bool) → Alg1State d n → Alg1State d n × α} (hF : GoodF ε lam F) (hG : GoodF ε lam G) :
    GoodF ε lam (fun ω st => if c st then F ω st else G ω st) where
  inv := fun ω st h => by
    by_cases hc : c st
    · simp only [hc, if_true]; exact hF.inv ω st h
    · simp only [hc, if_false]; exact hG.inv ω st h
  app := fun ω st => by
    by_cases h : c st
    · simp only [h, if_true]; exact hF.app ω st
    · simp only [h, if_false]; exact hG.app ω st
  loc := fun ω ω' st k hag hk => by
    by_cases h : c st
    · simp only [h, if_true] at hk ⊢; exact hF.loc ω ω' st k hag hk
    · simp only [h, if_false] at hk ⊢; exact hG.loc ω ω' st k hag hk
  cross := fun ω ω' st k hag h1 h2 h3 => by
    by_cases h : c st
    · simp only [h, if_true] at h2 ⊢; exact hF.cross ω ω' st k hag h1 h2 h3
    · simp only [h, if_false] at h2 ⊢; exact hG.cross ω ω' st k hag h1 h2 h3

theorem GoodF.diag {ε lam : ℝ} {N : ℕ} {α : Type} {G : Alg1State d n → (Fin N → Bool) → Alg1State d n → Alg1State d n × α}
    (hG : ∀ s, GoodF ε lam (G s)) : GoodF ε lam (fun ω st => G st ω st) where
  inv := fun ω st h => (hG st).inv ω st h
  app := fun ω st => (hG st).app ω st
  loc := fun ω ω' st k hag hk => (hG st).loc ω ω' st k hag hk
  cross := fun ω ω' st k hag h1 h2 h3 => (hG st).cross ω ω' st k hag h1 h2 h3

theorem GoodF.map {ε lam : ℝ} {N : ℕ} {α β : Type} {F : (Fin N → Bool) → Alg1State d n → Alg1State d n × α}
    (hF : GoodF ε lam F) (g : α → β) : GoodF ε lam (fun ω st => ((F ω st).1, g (F ω st).2)) where
  inv := fun ω st h => hF.inv ω st h
  app := fun ω st => hF.app ω st
  loc := fun ω ω' st k hag hk => by
    show ((F ω' st).1, g (F ω' st).2) = ((F ω st).1, g (F ω st).2)
    rw [hF.loc ω ω' st k hag hk]
  cross := fun ω ω' st k hag h1 h2 h3 => hF.cross ω ω' st k hag h1 h2 h3

theorem GoodF.congr {ε lam : ℝ} {N : ℕ} {α : Type} {F G : (Fin N → Bool) → Alg1State d n → Alg1State d n × α}
    (hG : GoodF ε lam G) (h : ∀ ω st, F ω st = G ω st) : GoodF ε lam F := by
  have : F = G := funext fun ω => funext fun st => h ω st
  subst this; exact hG

theorem good_measure {N : ℕ} (ε lam : ℝ) (B : Alg1State d n → Matrix (Fin d) (Fin d) ℂ)
    (θ : Alg1State d n → ℝ) :
    GoodF ε lam (N := N) (fun ω st => alg1Measure n ε lam ω (B st) (θ st) st) where
  inv := by
    intro ω st h
    refine ⟨?_, ?_, ?_⟩
    · simp [alg1Measure, h.len]
    · intro i hi
      simp only [alg1Measure, List.length_append, List.length_singleton] at hi ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [List.getElem_append_left hi]; exact h.flag i hi
      · subst hi; simp [h.len]
    · simp [alg1Measure, prodSteps_append, h.kraus]
  app := fun ω st => ⟨[⟨B st, θ st, alg1Bit ω st.ptr⟩], rfl, by simp [alg1Measure]⟩
  loc := by
    intro ω ω' st k hag hk
    simp only [alg1Measure] at hk ⊢
    rw [hag st.ptr (by omega)]
  cross := by
    intro ω ω' st k hag h1 h2 hlen
    simp only [alg1Measure] at h2 ⊢
    have : k = st.steps.length := by omega
    subst this
    simp [oT]

/-! ### alg1Pass in combinator form -/

section pass
variable (K : ℕ) (ε lam : ℝ) (A : Matrix (Fin d) (Fin d) ℂ)

noncomputable def nu (st : Alg1State d n) : ℝ := (A * gibbs st.H).trace.re

noncomputable def R1 {N : ℕ} (ω : Fin N → Bool) (st : Alg1State d n) :
    Alg1State d n × Option (Matrix (Fin d) (Fin d) ℂ) :=
  if nu A st ≤ 1 - 3 * ε / 4 then
    ((alg1Measure n ε lam ω A (nu A st + 3 * ε / 4) st).1,
      if (alg1Measure n ε lam ω A (nu A st + 3 * ε / 4) st).2 then some (-A) else none)
  else (st, none)

noncomputable def R2 (st0 : Alg1State d n) (o : Option (Matrix (Fin d) (Fin d) ℂ)) {N : ℕ}
    (ω : Fin N → Bool) (st : Alg1State d n) : Alg1State d n × Option (Matrix (Fin d) (Fin d) ℂ) :=
  if o.isNone ∧ 3 * ε / 4 ≤ nu A st0 then
    ((alg1Measure n ε lam ω (1 - A) (1 - nu A st0 + 3 * ε / 4) st).1,
      if (alg1Measure n ε lam ω (1 - A) (1 - nu A st0 + 3 * ε / 4) st).2 then some A else none)
  else (st, o)

noncomputable def Fin3 (st0 : Alg1State d n) (o : Option (Matrix (Fin d) (Fin d) ℂ))
    (st : Alg1State d n) : Alg1State d n × Bool × ℝ :=
  match o with
  | none => (st, true, nu A st0)
  | some L =>
    ({ st with
        H := st.H + (((ε / 8 : ℝ)) : ℂ) • L
        nmstk := st.nmstk + 1
        failed := st.failed || decide (st.nmstk + 1 = K) }, false, nu A st0)

lemma pass_eq {N : ℕ} (ω : Fin N → Bool) (st : Alg1State d n) :
    alg1Pass n K ε lam ω A st =
      Fin3 K ε A st (R2 ε lam A st (R1 ε lam A ω st).2 ω (R1 ε lam A ω st).1).2
        (R2 ε lam A st (R1 ε lam A ω st).2 ω (R1 ε lam A ω st).1).1 := by
  rfl

theorem good_R1 {N : ℕ} : GoodF ε lam (N := N) (fun ω st => R1 (n := n) ε lam A ω st) :=
  GoodF.congr (GoodF.ite (fun st => nu A st ≤ 1 - 3 * ε / 4)
    ((good_measure ε lam (fun _ => A) (fun st => nu A st + 3 * ε / 4)).map
      (fun b => if b then some (-A) else none))
    (GoodF.pure (fun st => (st, none)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) (fun ω st => rfl)

theorem good_R2 {N : ℕ} (st0 : Alg1State d n) (o : Option (Matrix (Fin d) (Fin d) ℂ)) :
    GoodF ε lam (N := N) (fun ω st => R2 ε lam A st0 o ω st) :=
  GoodF.congr (GoodF.ite (fun _ => o.isNone ∧ 3 * ε / 4 ≤ nu A st0)
    ((good_measure ε lam (fun _ => 1 - A) (fun _ => 1 - nu A st0 + 3 * ε / 4)).map
      (fun b => if b then some A else none))
    (GoodF.pure (fun st => (st, o)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) (fun ω st => rfl)

theorem good_Fin3 {N : ℕ} (st0 : Alg1State d n) (o : Option (Matrix (Fin d) (Fin d) ℂ)) :
    GoodF ε lam (N := N) (fun _ st => Fin3 K ε A st0 o st) :=
  GoodF.pure _ (fun st => by cases o <;> rfl) (fun st => by cases o <;> rfl) (fun st => by cases o <;> rfl)

theorem good_pass {N : ℕ} : GoodF ε lam (N := N) (fun ω st => alg1Pass n K ε lam ω A st) :=
  GoodF.congr (GoodF.bind (GoodF.bind (good_R1 ε lam A) (fun st0 o => good_R2 ε lam A st0 o))
    (fun st0 o => good_Fin3 K ε lam A st0 o)) (fun ω st => pass_eq K ε lam A ω st)

theorem good_loop {N : ℕ} (f : ℕ) : GoodF ε lam (N := N) (fun ω st => alg1Loop n K ε lam ω A f st) := by
  induction f with
  | zero => exact GoodF.pure (fun st => (st, 1 / 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | succ f ih =>
    exact GoodF.congr (GoodF.bind (good_pass K ε lam A)
      (fun st0 v => GoodF.ite (fun st => (v.1 || st.failed) = true)
        (GoodF.pure (fun st => (st, v.2)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) ih)) (fun ω st => rfl)

end pass

theorem good_round {N : ℕ} (K : ℕ) (ε lam : ℝ) (adv : Adversary d) :
    GoodF ε lam (N := N) (fun ω st => (alg1Round n K ε lam adv ω st, ())) :=
  GoodF.congr (GoodF.ite (fun st => st.failed = true)
    (GoodF.pure (fun st => ({ st with transcript := st.transcript ++ [(adv.obs st.transcript, 1 / 2)] }, ()))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (GoodF.bind (GoodF.diag (fun s => good_loop K ε lam (adv.obs s.transcript) (K + 1)))
      (fun st0 v => GoodF.pure (fun st => ({ st with transcript := st.transcript ++
          [(adv.obs st0.transcript, if st.failed then 1 / 2 else v)] }, ()))
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)))) (fun ω st => by
    unfold alg1Round
    by_cases h : st.failed = true
    · simp only [h, if_true]
    · simp only [h, if_false]; rfl)

theorem good_run {N : ℕ} (K : ℕ) (ε lam : ℝ) (adv : Adversary d) (t : ℕ) :
    GoodF ε lam (N := N) (fun ω st =>
      ((List.range t).foldl (fun st _ => alg1Round n K ε lam adv ω st) st, ())) := by
  induction t with
  | zero => exact GoodF.pure (fun st => (st, ())) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | succ t ih =>
    refine GoodF.congr (GoodF.bind ih (fun _ _ => good_round K ε lam adv)) ?_
    intro ω st
    simp [List.range_succ, List.foldl_append]

/-- the initial state of Algorithm 1 -/
def st0 : Alg1State d n := ⟨0, 0, false, 0, 1, [], []⟩

theorem run_eq (m K : ℕ) (ε lam : ℝ) (adv : Adversary d) (ω : Fin (2 * (m + K)) → Bool) :
    alg1Run n m K ε lam adv ω =
      ((List.range m).foldl (fun st _ => alg1Round n K ε lam adv ω st) st0, ()).1 := rfl

/-- **Prefix determinism**: the `j`-th measurement (observable, threshold) of the run, and whether
it exists, depend only on the outcome bits before position `j`. -/
theorem meas_prefix (m K : ℕ) (ε lam : ℝ) (adv : Adversary d) (ω ω' : Fin (2 * (m + K)) → Bool)
    (j : ℕ) (hag : AgreeBelow ω ω' j) :
    ((alg1Run n m K ε lam adv ω').steps[j]?).map oT = ((alg1Run n m K ε lam adv ω).steps[j]?).map oT := by
  have hG := good_run (n := n) (N := 2 * (m + K)) K ε lam adv m
  rw [run_eq, run_eq]
  by_cases h : (((List.range m).foldl (fun st _ => alg1Round n K ε lam adv ω st) st0, ()).1).ptr ≤ j
  · rw [hG.loc ω ω' st0 j hag h]
  · push Not at h
    exact hG.cross ω ω' st0 j hag (Nat.zero_le _) h rfl

theorem run_inv1 (m K : ℕ) (ε lam : ℝ) (adv : Adversary d) (ω : Fin (2 * (m + K)) → Bool) :
    Inv1 ε lam ω (alg1Run n m K ε lam adv ω) := by
  rw [run_eq]
  exact (good_run (n := n) (N := 2 * (m + K)) K ε lam adv m).inv ω st0
    ⟨rfl, fun i h => by simp [st0] at h, by simp [st0, prodSteps]⟩

/-! ### algorithm-specific invariants -/

def nfl (l : List (Alg1Step d)) : ℕ := l.countP (fun s => s.flag)

section pass2
variable (K : ℕ) (ε lam : ℝ)

theorem pass_shape {N : ℕ} (ω : Fin N → Bool) (A : Matrix (Fin d) (Fin d) ℂ) (st : Alg1State d n) :
    ∃ l : List (Alg1Step d),
      (alg1Pass n K ε lam ω A st).1.steps = st.steps ++ l ∧
      (alg1Pass n K ε lam ω A st).1.ptr = st.ptr + l.length ∧
      l.length ≤ 2 ∧ (∀ s ∈ l, s.obs = A ∨ s.obs = 1 - A) ∧
      (∀ j < l.length, nfl (l.take j) = 0) ∧
      (((alg1Pass n K ε lam ω A st).2.1 = true ∧ nfl l = 0 ∧
          (alg1Pass n K ε lam ω A st).1.nmstk = st.nmstk ∧
          (alg1Pass n K ε lam ω A st).1.failed = st.failed) ∨
        ((alg1Pass n K ε lam ω A st).2.1 = false ∧ nfl l = 1 ∧
          (alg1Pass n K ε lam ω A st).1.nmstk = st.nmstk + 1 ∧
          (alg1Pass n K ε lam ω A st).1.failed = (st.failed || decide (st.nmstk + 1 = K)))) := by
  set ν := (A * gibbs st.H).trace.re with hν
  by_cases c1 : ν ≤ 1 - 3 * ε / 4
  · cases hb1 : alg1Bit ω st.ptr
    · by_cases c2 : 3 * ε / 4 ≤ ν
      · cases hb2 : alg1Bit ω (st.ptr + 1)
        · refine ⟨[⟨A, ν + 3 * ε / 4, false⟩, ⟨1 - A, 1 - ν + 3 * ε / 4, false⟩], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first
          | (intro j hj; simp at hj; interval_cases j <;> simp [nfl])
          | simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2, nfl]
        · refine ⟨[⟨A, ν + 3 * ε / 4, false⟩, ⟨1 - A, 1 - ν + 3 * ε / 4, true⟩], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first
          | (intro j hj; simp at hj; interval_cases j <;> simp [nfl])
          | simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2, nfl]
      · refine ⟨[⟨A, ν + 3 * ε / 4, false⟩], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (intro j hj; simp at hj; interval_cases j <;> simp [nfl])
        | simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, nfl]
    · refine ⟨[⟨A, ν + 3 * ε / 4, true⟩], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (intro j hj; simp at hj; interval_cases j <;> simp [nfl])
      | simp [alg1Pass, alg1Measure, ← hν, c1, hb1, nfl]
  · by_cases c2 : 3 * ε / 4 ≤ ν
    · cases hb2 : alg1Bit ω st.ptr
      · refine ⟨[⟨1 - A, 1 - ν + 3 * ε / 4, false⟩], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (intro j hj; simp at hj; interval_cases j <;> simp [nfl])
        | simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2, nfl]
      · refine ⟨[⟨1 - A, 1 - ν + 3 * ε / 4, true⟩], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (intro j hj; simp at hj; interval_cases j <;> simp [nfl])
        | simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2, nfl]
    · refine ⟨[], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (intro j hj; simp at hj)
      | simp [alg1Pass, alg1Measure, ← hν, c1, c2, nfl]

/-- algorithm-specific invariant -/
structure Inv2 (st : Alg1State d n) : Prop where
  fail : st.failed = false → st.nmstk < K
  le : st.nmstk ≤ K
  nf : nfl st.steps = st.nmstk
  bud : ∀ i < st.steps.length, nfl (st.steps.take i) < K
  eff : ∀ s ∈ st.steps, ShadowTomography.UpperBound.IsEffect s.obs

lemma effect_compl {A : Matrix (Fin d) (Fin d) ℂ} (hA : ShadowTomography.UpperBound.IsEffect A) :
    ShadowTomography.UpperBound.IsEffect (1 - A) := ⟨hA.2, by simpa using hA.1⟩

theorem pass_inv2 {N : ℕ} (ω : Fin N → Bool) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : ShadowTomography.UpperBound.IsEffect A) (st : Alg1State d n)
    (hf : st.failed = false) (hI : Inv2 K st) :
    Inv2 K (alg1Pass n K ε lam ω A st).1 ∧
    (alg1Pass n K ε lam ω A st).1.ptr ≤ st.ptr + 2 ∧
    (((alg1Pass n K ε lam ω A st).2.1 = true ∧ (alg1Pass n K ε lam ω A st).1.nmstk = st.nmstk ∧
        (alg1Pass n K ε lam ω A st).1.failed = st.failed) ∨
      ((alg1Pass n K ε lam ω A st).2.1 = false ∧
        (alg1Pass n K ε lam ω A st).1.nmstk = st.nmstk + 1)) := by
  obtain ⟨l, hs, hp, hl2, hobs, htake, hcase⟩ := pass_shape K ε lam ω A st
  have hlt := hI.fail hf
  have hnf' : nfl (alg1Pass n K ε lam ω A st).1.steps = st.nmstk + nfl l := by
    rw [hs, nfl, List.countP_append]; rw [← hI.nf]; rfl
  have hbud : ∀ i < (alg1Pass n K ε lam ω A st).1.steps.length,
      nfl ((alg1Pass n K ε lam ω A st).1.steps.take i) < K := by
    intro i hi
    rw [hs] at hi ⊢
    rw [List.length_append] at hi
    by_cases hi1 : i < st.steps.length
    · rw [List.take_append_of_le_length hi1.le]; exact hI.bud i hi1
    · push Not at hi1
      rw [List.take_append, List.take_of_length_le hi1, nfl, List.countP_append]
      have := htake (i - st.steps.length) (by omega)
      rw [nfl] at this; rw [this, ← nfl, hI.nf]; omega
  have heff : ∀ s ∈ (alg1Pass n K ε lam ω A st).1.steps, ShadowTomography.UpperBound.IsEffect s.obs := by
    intro s hs'
    rw [hs, List.mem_append] at hs'
    rcases hs' with h | h
    · exact hI.eff s h
    · rcases hobs s h with h' | h'
      · rw [h']; exact hA
      · rw [h']; exact effect_compl hA
  rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨⟨fun h => by rw [h3]; exact hlt, by rw [h3]; exact hI.le, by rw [hnf', h2, h3]; rfl,
      hbud, heff⟩, by omega, Or.inl ⟨h1, h3, h4⟩⟩
  · refine ⟨⟨fun h => ?_, by rw [h3]; omega, by rw [hnf', h2, h3], hbud, heff⟩, by omega,
      Or.inr ⟨h1, h3⟩⟩
    rw [h4, hf, Bool.false_or, decide_eq_false_iff_not] at h
    rw [h3]; omega

theorem loop_inv2 {N : ℕ} (ω : Fin N → Bool) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : ShadowTomography.UpperBound.IsEffect A) (f : ℕ) : ∀ (st : Alg1State d n),
    st.failed = false → Inv2 K st →
    Inv2 K (alg1Loop n K ε lam ω A f st).1 ∧
    (alg1Loop n K ε lam ω A f st).1.ptr + 2 * st.nmstk ≤ st.ptr + 2 + 2 * (alg1Loop n K ε lam ω A f st).1.nmstk := by
  induction f with
  | zero => intro st _ hI; exact ⟨hI, by simp [alg1Loop]⟩
  | succ f ih =>
    intro st hf hI
    obtain ⟨hI', hp, hc⟩ := pass_inv2 K ε lam ω A hA st hf hI
    simp only [alg1Loop]
    split_ifs with hstop
    · refine ⟨hI', ?_⟩
      rcases hc with ⟨-, h2, -⟩ | ⟨-, h2⟩ <;> simp only [h2] <;> omega
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hstop
      obtain ⟨hs1, hs2⟩ := hstop
      have hn : (alg1Pass n K ε lam ω A st).1.nmstk = st.nmstk + 1 := by
        rcases hc with ⟨h1, -, -⟩ | ⟨-, h2⟩
        · rw [h1] at hs1; exact absurd hs1 (by simp)
        · exact h2
      obtain ⟨hI2, hp2⟩ := ih _ hs2 hI'
      exact ⟨hI2, by omega⟩

theorem round_inv2 (adv : Adversary d) {N : ℕ} (ω : Fin N → Bool) (st : Alg1State d n) (hI : Inv2 K st) :
    Inv2 K (alg1Round n K ε lam adv ω st) ∧
    (alg1Round n K ε lam adv ω st).ptr + 2 * st.nmstk ≤ st.ptr + 2 + 2 * (alg1Round n K ε lam adv ω st).nmstk := by
  unfold alg1Round
  by_cases hf : st.failed = true
  · simp only [hf, if_true]
    exact ⟨⟨fun h => by simp at h, hI.le, hI.nf, hI.bud, hI.eff⟩, by simp⟩
  · simp only [hf, if_false]
    have hf' : st.failed = false := by simpa using hf
    obtain ⟨h1, h2⟩ := loop_inv2 K ε lam ω (adv.obs st.transcript) (adv.isEffect _) (K + 1) st hf' hI
    exact ⟨⟨h1.fail, h1.le, h1.nf, h1.bud, h1.eff⟩, h2⟩

theorem run_inv2 (m : ℕ) (hK : 1 ≤ K) (adv : Adversary d) {N : ℕ} (ω : Fin N → Bool) (t : ℕ) :
    Inv2 K ((List.range t).foldl (fun st _ => alg1Round n K ε lam adv ω st) (st0 (d := d) (n := n))) ∧
    ((List.range t).foldl (fun st _ => alg1Round n K ε lam adv ω st) (st0 (d := d) (n := n))).ptr ≤
      2 * t + 2 * ((List.range t).foldl (fun st _ => alg1Round n K ε lam adv ω st) (st0 (d := d) (n := n))).nmstk := by
  induction t with
  | zero =>
    refine ⟨⟨fun _ => by simp [st0]; omega, by simp [st0], by simp [st0, nfl], by simp [st0], by simp [st0]⟩,
      by simp [st0]⟩
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := round_inv2 K ε lam adv ω _ ih.1
    exact ⟨h1, by omega⟩

end pass2

/-- the run performs at most `2(m+K)` measurements -/
theorem run_ptr_le (m K : ℕ) (hK : 1 ≤ K) (ε lam : ℝ) (adv : Adversary d) (ω : Fin (2 * (m + K)) → Bool) :
    (alg1Run n m K ε lam adv ω).ptr ≤ 2 * (m + K) := by
  obtain ⟨h1, h2⟩ := run_inv2 (n := n) K ε lam m hK adv ω m
  have := h1.le
  rw [run_eq]; simp only
  omega

theorem run_inv2' (m K : ℕ) (hK : 1 ≤ K) (ε lam : ℝ) (adv : Adversary d) (ω : Fin (2 * (m + K)) → Bool) :
    Inv2 K (alg1Run n m K ε lam adv ω) := (run_inv2 (n := n) K ε lam m hK adv ω m).1

end L47


open scoped ComplexOrder Kronecker MatrixOrder
open Matrix OptimalSpectrum.Entangled OnlineShadow.LogRate

set_option autoImplicit false

namespace L47A

variable {d r n : ℕ}

/-- splitting the purified index -/
def eqv : (Fin n → Fin d × Fin r) ≃ (Fin n → Fin d) × (Fin n → Fin r) :=
  Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin d) (fun _ => Fin r)

/-- `M ⊗ 1_{R^{⊗n}}` on the purified register -/
noncomputable def lift (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ :=
  (M ⊗ₖ (1 : Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ)).submatrix eqv eqv

lemma lift_apply (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (y y' : Fin n → Fin d × Fin r) :
    lift M y y' = M (fun k => (y k).1) (fun k => (y' k).1) *
      (1 : Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ) (fun k => (y k).2) (fun k => (y' k).2) := by
  rfl

noncomputable def liftHom :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ →⋆ₐ[ℂ] Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ where
  toFun := lift
  map_one' := by
    simp only [lift, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  map_mul' := fun M N => by
    simp only [lift]
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := by simp [lift]
  map_add' := fun M N => by simp only [lift, Matrix.add_kronecker]; rfl
  commutes' := fun c => by
    simp only [lift, Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    ext y y'
    have := congrFun (congrFun (Matrix.submatrix_one_equiv (α := ℂ) (eqv (d := d) (r := r) (n := n))) y) y'
    simp only [Matrix.submatrix_apply, Matrix.smul_apply] at this ⊢
    rw [this]
  map_star' := fun M => by
    simp only [lift, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

lemma liftHom_apply (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    liftHom (r := r) M = lift M := rfl

lemma liftHom_continuous : Continuous (liftHom (d := d) (r := r) (n := n)) :=
  LinearMap.continuous_of_finiteDimensional (liftHom (d := d) (r := r) (n := n)).toAlgHom.toLinearMap

lemma lift_cfc (f : ℝ → ℝ) (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hM : IsSelfAdjoint M)
    (hf : Continuous f) : lift (r := r) (cfc f M) = cfc f (lift (r := r) M) := by
  have hM' : IsSelfAdjoint (liftHom (r := r) M) := by
    unfold IsSelfAdjoint; rw [← map_star, hM.star_eq]
  have := StarAlgHom.map_cfc (liftHom (d := d) (r := r) (n := n)) f M hf.continuousOn
    liftHom_continuous hM hM'
  simpa [liftHom_apply] using this

/-! ### tensor-family algebra (from the published proof of Lemma 4.5) -/

section Kron
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma kron_mul (H H' : Fin n → Matrix ι ι ℂ) :
    kronFamily H * kronFamily H' = kronFamily (fun i => H i * H' i) := by
  ext x y
  simp only [kronFamily, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma kron_one : kronFamily (fun _ : Fin n => (1 : Matrix ι ι ℂ)) = 1 := by
  ext x y
  simp only [kronFamily, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma one_apply_pi (x y : Fin n → ι) :
    (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) x y = ∏ k, (1 : Matrix ι ι ℂ) (x k) (y k) := by
  rw [← kron_one]; rfl

lemma copyOp_apply' (j : Fin n) (M : Matrix ι ι ℂ) (x y : Fin n → ι) :
    copyOp j M x y = ∏ k, (if k = j then M else 1) (x k) (y k) := rfl

lemma copyOp_one (j : Fin n) : copyOp j (1 : Matrix ι ι ℂ) = 1 := by
  unfold copyOp
  rw [← kron_one]
  congr 1
  funext i
  split_ifs <;> rfl

lemma copyOp_sub (j : Fin n) (M M' : Matrix ι ι ℂ) :
    copyOp j (M - M') = copyOp j M - copyOp j M' := by
  ext x y
  simp only [Matrix.sub_apply, copyOp_apply']
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [if_true]
  have : ∀ (N : Matrix ι ι ℂ), ∏ k ∈ Finset.univ.erase j, (if k = j then N else 1) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase j, (1 : Matrix ι ι ℂ) (x k) (y k) := fun N =>
    Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
  rw [this, this, this, Matrix.sub_apply]; ring

lemma copyOp_eq_submatrix (j : Fin n) (M : Matrix ι ι ℂ) :
    copyOp j M = (M ⊗ₖ (1 : Matrix ({i // i ≠ j} → ι) ({i // i ≠ j} → ι) ℂ)).submatrix
      (Equiv.piSplitAt j (fun _ => ι)) (Equiv.piSplitAt j (fun _ => ι)) := by
  ext x y
  rw [copyOp_apply', Matrix.submatrix_apply, Matrix.kronecker_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [if_true]
  congr 1
  rw [Matrix.one_apply]
  by_cases h : ∀ i, i ≠ j → x i = y i
  · have e : (Equiv.piSplitAt j (fun _ => ι) x).2 = (Equiv.piSplitAt j (fun _ => ι) y).2 := by
      funext k
      exact h k.1 k.2
    rw [if_pos e]
    apply Finset.prod_eq_one
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi), Matrix.one_apply, if_pos (h i (Finset.ne_of_mem_erase hi))]
  · push Not at h
    obtain ⟨i, hij, hi⟩ := h
    have e : ¬ (Equiv.piSplitAt j (fun _ => ι) x).2 = (Equiv.piSplitAt j (fun _ => ι) y).2 := by
      intro e
      exact hi (congrFun e ⟨i, hij⟩)
    rw [if_neg e]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩) (by simp [hij, hi])

lemma copyOp_posSemidef (j : Fin n) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (copyOp j M).PosSemidef := by
  rw [copyOp_eq_submatrix]
  exact (posSemidef_submatrix_equiv _).mpr (hM.kronecker Matrix.PosSemidef.one)

end Kron

/-- the lifted observable commutes with the purification map -/
lemma lift_liftObs (B : Matrix (Fin d) (Fin d) ℂ) :
    lift (r := r) (liftObs n B) = liftObs n (B ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) := by
  have h1 : ∀ j : Fin n, lift (r := r) (copyOp j B) = copyOp j (B ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) := by
    intro j
    ext y y'
    rw [lift_apply, copyOp_apply', copyOp_apply', one_apply_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k = j
    · subst hk; simp only [if_true]; rfl
    · simp only [hk, if_false]
      rw [← Matrix.one_kronecker_one, Matrix.kronecker_apply]
  have h2 := map_sum (liftHom (d := d) (r := r) (n := n)) (fun j => copyOp j B) Finset.univ
  unfold liftObs
  rw [← liftHom_apply, map_smul, h2]
  simp only [liftHom_apply, h1]

/-! ### the purified product state -/

/-- `|ψ⟩⟨ψ|` -/
def projM (ψ : Fin d × Fin r → ℂ) : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ := fun x y => ψ x * star (ψ y)

/-- `(|ψ⟩⟨ψ|)^{⊗n}` -/
def Psi (ψ : Fin d × Fin r → ℂ) (n : ℕ) : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ :=
  kronFamily (fun _ : Fin n => projM ψ)

lemma trace_lift_mul (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) :
    (lift (r := r) X * Psi ψ n).trace = (X * ShadowTomography.UpperBound.tensorPow (marginal ψ) n).trace := by
  have key : ∀ a a' : Fin n → Fin d,
      ∑ b : Fin n → Fin r, ∑ b' : Fin n → Fin r, (1 : Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ) b b' *
        ∏ k, (ψ (a' k, b' k) * star (ψ (a k, b k))) =
      ShadowTomography.UpperBound.tensorPow (marginal ψ) n a' a := by
    intro a a'
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    unfold ShadowTomography.UpperBound.tensorPow marginal
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have e1 : (lift (r := r) X * Psi ψ n).trace =
      ∑ p : (Fin n → Fin d) × (Fin n → Fin r), ∑ p' : (Fin n → Fin d) × (Fin n → Fin r),
        lift (r := r) X (eqv.symm p) (eqv.symm p') * Psi ψ n (eqv.symm p') (eqv.symm p) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← Equiv.sum_comp (eqv (d := d) (r := r) (n := n)).symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp (eqv (d := d) (r := r) (n := n)).symm]
  have e2 : ∀ (a a' : Fin n → Fin d) (b b' : Fin n → Fin r),
      lift (r := r) X (eqv.symm (a, b)) (eqv.symm (a', b')) * Psi ψ n (eqv.symm (a', b')) (eqv.symm (a, b)) =
      X a a' * ((1 : Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ) b b' *
        ∏ k, (ψ (a' k, b' k) * star (ψ (a k, b k)))) := by
    intro a a' b b'
    simp only [lift_apply, Psi, kronFamily, projM, Matrix.of_apply]
    rw [mul_assoc]; rfl
  rw [e1]
  simp only [Fintype.sum_prod_type, e2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

lemma Psi_eq_vec (ψ : Fin d × Fin r → ℂ) :
    Psi ψ n = vecMulVec (fun y => ∏ k, ψ (y k)) (star (fun y => ∏ k, ψ (y k))) := by
  ext y y'
  simp only [Psi, kronFamily, projM, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, star_prod,
    Finset.prod_mul_distrib]

lemma Psi_psd (ψ : Fin d × Fin r → ℂ) : (Psi ψ n).PosSemidef := by
  rw [Psi_eq_vec]; exact posSemidef_vecMulVec_self_star _

lemma unit_sum (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : ∑ x, ψ x * star (ψ x) = 1 := by
  have : ∀ x, ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [this]; exact_mod_cast hψ

lemma Psi_trace (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : (Psi ψ n).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Psi, kronFamily, projM, Matrix.of_apply]
  have h := Finset.prod_univ_sum (fun (_ : Fin n) => (Finset.univ : Finset (Fin d × Fin r)))
    (fun _ x => ψ x * star (ψ x))
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  simp only [unit_sum ψ hψ, Finset.prod_const_one]

lemma projM_mul_self (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : projM ψ * projM ψ = projM ψ := by
  ext x y
  simp only [projM, Matrix.mul_apply]
  have : ∑ z, ψ x * star (ψ z) * (ψ z * star (ψ y)) = ψ x * star (ψ y) * ∑ z, ψ z * star (ψ z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [this, unit_sum ψ hψ, mul_one]

lemma projM_herm (ψ : Fin d × Fin r → ℂ) : (projM ψ)ᴴ = projM ψ := by
  ext x y
  simp [projM, Matrix.conjTranspose_apply, mul_comm]

lemma numberOp_eq' (ψ : Fin d × Fin r → ℂ) :
    numberOp ψ n = ∑ j : Fin n, copyOp j (1 - projM ψ) := by
  unfold numberOp slotProj
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [copyOp_sub, copyOp_one]
  rfl

lemma energy_Psi (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : energy ψ n (Psi ψ n) = 0 := by
  have h : numberOp ψ n * Psi ψ n = 0 := by
    rw [numberOp_eq', Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [copyOp_sub, copyOp_one, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]
    unfold copyOp Psi
    rw [kron_mul]
    congr 1
    funext k
    split_ifs
    · exact (projM_mul_self ψ hψ).symm
    · exact (Matrix.one_mul _).symm
  unfold energy
  rw [h, Matrix.trace_zero, Complex.zero_re, mul_zero]

lemma trace_mul_psd {κ : Type} [Fintype κ] [DecidableEq κ] {M τ : Matrix κ κ ℂ}
    (hM : M.PosSemidef) (hτ : τ.PosSemidef) : 0 ≤ (M * τ).trace.re := by
  have h0 : 0 ≤ M := nonneg_iff_posSemidef.mpr hM
  set s := CFC.sqrt M with hsdef
  have hs : s * s = M := CFC.sqrt_mul_sqrt_self M h0
  have hsa : sᴴ = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg M)).star_eq
  have htr : (M * τ).trace = (sᴴ * τ * s).trace := by
    rw [hsa, ← hs, Matrix.mul_assoc, Matrix.trace_mul_comm s (s * τ)]
  rw [htr]
  have := (hτ.conjTranspose_mul_mul_same s).trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

lemma compl_projM_psd (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : (1 - projM ψ).PosSemidef := by
  have : (1 - projM ψ) = (1 - projM ψ)ᴴ * (1 - projM ψ) := by
    rw [conjTranspose_sub, conjTranspose_one, projM_herm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, projM_mul_self ψ hψ]; abel
  rw [this]; exact posSemidef_conjTranspose_mul_self _

lemma energy_nonneg (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {τ : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ} (hτ : τ.PosSemidef) :
    0 ≤ energy ψ n τ := by
  have hN : (numberOp ψ n).PosSemidef := by
    rw [numberOp_eq']
    exact Matrix.posSemidef_sum _ (fun j _ => copyOp_posSemidef j (compl_projM_psd ψ hψ))
  unfold energy
  exact mul_nonneg (by positivity) (trace_mul_psd hN hτ)

lemma energy_add (ψ : Fin d × Fin r → ℂ) (a b : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ) :
    energy ψ n (a + b) = energy ψ n a + energy ψ n b := by
  unfold energy; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring

/-! ### the soft Kraus operators on the purified register -/

lemma logistic_cont (b lam : ℝ) : Continuous (logistic b lam) := by
  unfold logistic
  exact continuous_const.div (continuous_const.add
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    (fun x => by positivity)

lemma logistic_nonneg (b lam x : ℝ) : 0 ≤ logistic b lam x := by unfold logistic; positivity

lemma logistic_le_one (b lam x : ℝ) : logistic b lam x ≤ 1 := by
  unfold logistic
  rw [div_le_one (by positivity)]
  linarith [Real.exp_pos (lam * (b - x))]

lemma kron_conjTranspose {ι : Type} [Fintype ι] (H : Fin n → Matrix ι ι ℂ) :
    (kronFamily H)ᴴ = kronFamily (fun i => (H i)ᴴ) := by
  ext x y
  simp only [kronFamily, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]

lemma copyOp_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι] (j : Fin n) (M : Matrix ι ι ℂ) :
    (copyOp j M)ᴴ = copyOp j Mᴴ := by
  unfold copyOp
  rw [kron_conjTranspose]
  congr 1
  funext i
  split_ifs <;> simp

lemma liftObs_sa {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : IsSelfAdjoint M) :
    IsSelfAdjoint (liftObs n M) := by
  unfold IsSelfAdjoint liftObs
  rw [star_smul, star_sum]
  have h1 : star (1 / (n : ℂ)) = 1 / (n : ℂ) := by simp
  have h2 : ∀ j : Fin n, star (copyOp j M) = copyOp j M := fun j => by
    rw [Matrix.star_eq_conjTranspose, copyOp_conjTranspose, ← Matrix.star_eq_conjTranspose, hM.star_eq]
  simp only [h1, h2]

lemma kron_one_sa {M : Matrix (Fin d) (Fin d) ℂ} (hM : IsSelfAdjoint M) :
    IsSelfAdjoint (M ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) := by
  unfold IsSelfAdjoint
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.star_eq_conjTranspose, hM.star_eq]

lemma sqrt_comp {κ : Type} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) (hX : IsSelfAdjoint X)
    (f : ℝ → ℝ) (hf : Continuous f) :
    cfc (fun x => Real.sqrt (f x)) X = cfc Real.sqrt (cfc f X) :=
  cfc_comp Real.sqrt f X hX Real.continuous_sqrt.continuousOn hf.continuousOn

lemma one_sub_cfc {κ : Type} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) (hX : IsSelfAdjoint X)
    (f : ℝ → ℝ) (hf : Continuous f) :
    1 - cfc f X = cfc (fun x => 1 - f x) X := by
  rw [cfc_sub (fun _ => (1 : ℝ)) f X continuousOn_const hf.continuousOn, cfc_const_one ℝ X hX]

/-- the purified soft Kraus operator -/
theorem lift_softKraus (ε lam θ : ℝ) (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsSelfAdjoint B) (b : Bool) :
    lift (r := r) (softKraus n ε lam θ B b) =
      if b then cfc Real.sqrt (cfc (logistic (θ - ε / 8) lam) (liftObs n (B ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))))
      else cfc Real.sqrt (1 - cfc (logistic (θ - ε / 8) lam) (liftObs n (B ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))) := by
  have hX : IsSelfAdjoint (liftObs n (B ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) := liftObs_sa _ (kron_one_sa hB)
  have hc := logistic_cont (θ - ε / 8) lam
  unfold softKraus
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [lift_cfc (fun x => Real.sqrt (1 - logistic (θ - ε / 8) lam x)) _ (liftObs_sa B hB)
      (Real.continuous_sqrt.comp (continuous_const.sub hc)), lift_liftObs,
      one_sub_cfc _ hX _ hc]
    exact sqrt_comp _ hX _ (continuous_const.sub hc)
  · simp only [if_true]
    rw [lift_cfc (fun x => Real.sqrt (logistic (θ - ε / 8) lam x)) _ (liftObs_sa B hB)
      (Real.continuous_sqrt.comp hc), lift_liftObs]
    exact sqrt_comp _ hX _ hc

/-- the two Kraus operators: squares and completeness -/
lemma kraus_sq {κ : Type} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) (hX : IsSelfAdjoint X)
    (f : ℝ → ℝ) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    cfc Real.sqrt (cfc f X) * cfc Real.sqrt (cfc f X) = cfc f X ∧
    cfc Real.sqrt (1 - cfc f X) * cfc Real.sqrt (1 - cfc f X) = 1 - cfc f X ∧
    (cfc Real.sqrt (cfc f X))ᴴ = cfc Real.sqrt (cfc f X) ∧
    (cfc Real.sqrt (1 - cfc f X))ᴴ = cfc Real.sqrt (1 - cfc f X) := by
  have hg : Continuous (fun x => 1 - f x) := continuous_const.sub hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sqrt_comp X hX f hf, ← cfc_mul (fun x => Real.sqrt (f x)) (fun x => Real.sqrt (f x)) X
      (Real.continuous_sqrt.comp hf).continuousOn (Real.continuous_sqrt.comp hf).continuousOn]
    congr 1; funext x; exact Real.mul_self_sqrt (h0 x)
  · rw [one_sub_cfc X hX f hf, ← sqrt_comp X hX _ hg, ← cfc_mul (fun x => Real.sqrt (1 - f x))
      (fun x => Real.sqrt (1 - f x)) X (Real.continuous_sqrt.comp hg).continuousOn
      (Real.continuous_sqrt.comp hg).continuousOn]
    congr 1; funext x; exact Real.mul_self_sqrt (by linarith [h1 x])
  · exact (cfc_predicate (p := IsSelfAdjoint) Real.sqrt (cfc f X)).star_eq
  · exact (cfc_predicate (p := IsSelfAdjoint) Real.sqrt (1 - cfc f X)).star_eq

/-- every density matrix has a purification -/
theorem purif (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    ∃ ψ : Fin d × Fin d → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 ∧ marginal ψ = ρ := by
  set s := CFC.sqrt ρ with hsdef
  have h0 : 0 ≤ ρ := nonneg_iff_posSemidef.mpr hρ.1
  have hs : s * s = ρ := CFC.sqrt_mul_sqrt_self ρ h0
  have hsa : sᴴ = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ)).star_eq
  have hm : marginal (fun x : Fin d × Fin d => s x.1 x.2) = s * sᴴ := by
    ext i j; simp [marginal, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine ⟨fun x => s x.1 x.2, ?_, by rw [hm, hsa, hs]⟩
  have htr : (s * sᴴ).trace = 1 := by rw [hsa, hs]; exact hρ.2
  have : ((∑ x : Fin d × Fin d, ‖s x.1 x.2‖ ^ 2 : ℝ) : ℂ) = (s * sᴴ).trace := by
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj']; rfl
  rw [htr] at this
  exact_mod_cast this

end L47A


namespace L47D

open L47 L47A L47C

variable {d : ℕ}

section defs
variable (n m K : ℕ) (ε lam : ℝ) (adv : Adversary d)

/-- the `j`-th measurement (observable, threshold) of the run, if any -/
noncomputable def meas (ω : Fin (2 * (m + K)) → Bool) (j : ℕ) : Option (Matrix (Fin d) (Fin d) ℂ × ℝ) :=
  ((alg1Run n m K ε lam adv ω).steps[j]?).map oT

/-- the Kraus operator applied at position `j` -/
noncomputable def Kr (ω : Fin (2 * (m + K)) → Bool) (j : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  match meas n m K ε lam adv ω j with
  | some p => softKraus n ε lam p.2 p.1 (alg1Bit ω j)
  | none => if alg1Bit ω j then 0 else 1

/-- product of the first `j` Kraus operators -/
noncomputable def PK (ω : Fin (2 * (m + K)) → Bool) : ℕ → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ
  | 0 => 1
  | j + 1 => Kr n m K ε lam adv ω j * PK ω j

/-- the sub-normalised purified state after the first `j` positions -/
noncomputable def sig (ψ : Fin d × Fin d → ℂ) (ω : Fin (2 * (m + K)) → Bool) (j : ℕ) :
    Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ :=
  lift (r := d) (PK n m K ε lam adv ω j) * Psi ψ n * (lift (r := d) (PK n m K ε lam adv ω j))ᴴ

/-- a bad outcome at position `j` -/
def bad (ρ : Matrix (Fin d) (Fin d) ℂ) (ω : Fin (2 * (m + K)) → Bool) (j : ℕ) : Prop :=
  ∃ p, meas n m K ε lam adv ω j = some p ∧
    ((IsLowTest ρ p.1 p.2 ε ∧ alg1Bit ω j = true) ∨ (IsHighTest ρ p.1 p.2 ∧ alg1Bit ω j = false))

end defs

/-- number of `true` bits before position `j` -/
def fl {N : ℕ} (ω : Fin N → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => fl ω j + (if alg1Bit ω j then 1 else 0)

lemma agree_mono {N : ℕ} {ω ω' : Fin N → Bool} {j i : ℕ} (h : AgreeBelow ω ω' j) (hi : i ≤ j) :
    AgreeBelow ω ω' i := fun k hk => h k (by omega)

lemma bit_flip {N : ℕ} (l i : ℕ) (ω : Fin N → Bool) :
    alg1Bit (flp l ω) i = if i = l ∧ i < N then !alg1Bit ω i else alg1Bit ω i := by
  unfold alg1Bit flp
  by_cases h : i < N
  · simp only [h, dif_pos, and_true]
  · simp [h]

lemma agree_flip {N : ℕ} (l j : ℕ) (hj : j ≤ l) (ω : Fin N → Bool) : AgreeBelow ω (flp l ω) j := by
  intro i hi
  rw [bit_flip]
  have : ¬ (i = l ∧ i < N) := fun h => by omega
  simp [this]

lemma fl_agree {N : ℕ} {ω ω' : Fin N → Bool} : ∀ j, AgreeBelow ω ω' j → fl ω' j = fl ω j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [fl]
    rw [fl_agree j (agree_mono h (by omega)), h j (by omega)]

section agree
variable {n m K : ℕ} {ε lam : ℝ} {adv : Adversary d}

lemma meas_agree {ω ω' : Fin (2 * (m + K)) → Bool} {j : ℕ} (h : AgreeBelow ω ω' j) :
    meas n m K ε lam adv ω' j = meas n m K ε lam adv ω j := meas_prefix m K ε lam adv ω ω' j h

lemma Kr_agree {ω ω' : Fin (2 * (m + K)) → Bool} {j : ℕ} (h : AgreeBelow ω ω' (j + 1)) :
    Kr n m K ε lam adv ω' j = Kr n m K ε lam adv ω j := by
  unfold Kr
  rw [meas_agree (agree_mono h (by omega)), h j (by omega)]

lemma PK_agree {ω ω' : Fin (2 * (m + K)) → Bool} : ∀ j, AgreeBelow ω ω' j →
    PK n m K ε lam adv ω' j = PK n m K ε lam adv ω j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [PK]
    rw [Kr_agree h, PK_agree j (agree_mono h (by omega))]

lemma sig_agree (ψ : Fin d × Fin d → ℂ) {ω ω' : Fin (2 * (m + K)) → Bool} {j : ℕ} (h : AgreeBelow ω ω' j) :
    sig n m K ε lam adv ψ ω' j = sig n m K ε lam adv ψ ω j := by
  unfold sig; rw [PK_agree j h]

lemma bad_agree (ρ : Matrix (Fin d) (Fin d) ℂ) {ω ω' : Fin (2 * (m + K)) → Bool} {j : ℕ}
    (h : AgreeBelow ω ω' (j + 1)) : bad n m K ε lam adv ρ ω' j ↔ bad n m K ε lam adv ρ ω j := by
  unfold bad
  rw [meas_agree (agree_mono h (by omega)), h j (by omega)]

lemma good_agree (ρ : Matrix (Fin d) (Fin d) ℂ) {ω ω' : Fin (2 * (m + K)) → Bool} {j : ℕ}
    (h : AgreeBelow ω ω' j) :
    (∀ i < j, ¬ bad n m K ε lam adv ρ ω' i) ↔ (∀ i < j, ¬ bad n m K ε lam adv ρ ω i) := by
  constructor
  · intro hh i hi; rw [← bad_agree ρ (agree_mono h (by omega))]; exact hh i hi
  · intro hh i hi; rw [bad_agree ρ (agree_mono h (by omega))]; exact hh i hi

end agree

section sigs
variable {n m K : ℕ} {ε lam : ℝ} {adv : Adversary d}

lemma lift_one : lift (r := d) (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) = 1 := by
  rw [← liftHom_apply]; exact map_one _

lemma lift_zero : lift (r := d) (0 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) = 0 := by
  rw [← liftHom_apply]; exact map_zero _

lemma lift_mul (M M' : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    lift (r := d) (M * M') = lift (r := d) M * lift (r := d) M' := by
  rw [← liftHom_apply, map_mul]; rfl

lemma lift_conjTranspose (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    lift (r := d) Mᴴ = (lift (r := d) M)ᴴ := by
  rw [← Matrix.star_eq_conjTranspose, ← liftHom_apply, map_star]; rfl

lemma sig_succ (ψ : Fin d × Fin d → ℂ) (ω : Fin (2 * (m + K)) → Bool) (j : ℕ) :
    sig n m K ε lam adv ψ ω (j + 1) =
      lift (r := d) (Kr n m K ε lam adv ω j) * sig n m K ε lam adv ψ ω j *
        (lift (r := d) (Kr n m K ε lam adv ω j))ᴴ := by
  unfold sig; simp only [PK]
  rw [lift_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

lemma sig_zero (ψ : Fin d × Fin d → ℂ) (ω : Fin (2 * (m + K)) → Bool) :
    sig n m K ε lam adv ψ ω 0 = Psi ψ n := by
  unfold sig; simp only [PK, lift_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

lemma sig_psd (ψ : Fin d × Fin d → ℂ) (ω : Fin (2 * (m + K)) → Bool) (j : ℕ) :
    (sig n m K ε lam adv ψ ω j).PosSemidef :=
  (Psi_psd ψ).mul_mul_conjTranspose_same _

end sigs

lemma trace_sandwich {κ : Type} [Fintype κ] (A σ : Matrix κ κ ℂ) :
    (A * σ * A).trace = (A * A * σ).trace := by
  rw [Matrix.trace_mul_comm (A * σ) A, ← Matrix.mul_assoc]

/-- one soft binary measurement on the purified register: the facts used at an inner node -/
theorem quantum_node (n : ℕ) (ε lam : ℝ) (hε : 0 < ε) (hlam : 0 < lam) (hlamn : lam ≤ n)
    (hnε : 4608 < (n : ℝ) * ε ^ 2) (ψ : Fin d × Fin d → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (B : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) (hB : ShadowTomography.UpperBound.IsEffect B)
    (σ : Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ) (hσ : σ.PosSemidef) :
    (lift (r := d) (softKraus n ε lam θ B false) * σ * (lift (r := d) (softKraus n ε lam θ B false))ᴴ).trace.re +
      (lift (r := d) (softKraus n ε lam θ B true) * σ * (lift (r := d) (softKraus n ε lam θ B true))ᴴ).trace.re =
      σ.trace.re ∧
    energy ψ n (lift (r := d) (softKraus n ε lam θ B false) * σ * (lift (r := d) (softKraus n ε lam θ B false))ᴴ) +
      energy ψ n (lift (r := d) (softKraus n ε lam θ B true) * σ * (lift (r := d) (softKraus n ε lam θ B true))ᴴ) -
      energy ψ n σ ≤ 2 * lam ^ 2 / (n : ℝ) ^ 2 *
        (lift (r := d) (softKraus n ε lam θ B true) * σ * (lift (r := d) (softKraus n ε lam θ B true))ᴴ).trace.re ∧
    (IsLowTest (marginal ψ) B θ ε →
      (lift (r := d) (softKraus n ε lam θ B true) * σ * (lift (r := d) (softKraus n ε lam θ B true))ᴴ).trace.re ≤
        2 * Real.exp (-(lam * ε / 16)) * σ.trace.re + 4608 / ε ^ 2 *
          energy ψ n (lift (r := d) (softKraus n ε lam θ B true) * σ * (lift (r := d) (softKraus n ε lam θ B true))ᴴ)) ∧
    (IsHighTest (marginal ψ) B θ →
      (lift (r := d) (softKraus n ε lam θ B false) * σ * (lift (r := d) (softKraus n ε lam θ B false))ᴴ).trace.re ≤
        2 * Real.exp (-(lam * ε / 16)) * σ.trace.re + 4608 / ε ^ 2 *
          energy ψ n (lift (r := d) (softKraus n ε lam θ B false) * σ * (lift (r := d) (softKraus n ε lam θ B false))ᴴ)) := by
  have hBsa : IsSelfAdjoint B := hB.1.1
  have hX : IsSelfAdjoint (liftObs n (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))) := liftObs_sa _ (kron_one_sa hBsa)
  have hS1 := lift_softKraus (r := d) (n := n) ε lam θ B hBsa true
  have hS0 := lift_softKraus (r := d) (n := n) ε lam θ B hBsa false
  simp only [if_true, Bool.false_eq_true, if_false] at hS1 hS0
  rw [hS1, hS0]
  obtain ⟨q1, q0, h1, h0⟩ := kraus_sq _ hX _ (logistic_cont (θ - ε / 8) lam) (logistic_nonneg _ _) (logistic_le_one _ _)
  rw [h1, h0]
  set F := cfc (logistic (θ - ε / 8) lam) (liftObs n (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))) with hF
  have t1 : (cfc Real.sqrt F * σ * cfc Real.sqrt F).trace = (F * σ).trace := by rw [trace_sandwich, q1]
  have t0 : (cfc Real.sqrt (1 - F) * σ * cfc Real.sqrt (1 - F)).trace = σ.trace - (F * σ).trace := by
    rw [trace_sandwich, q0, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  have hcor := OnlineShadow.LogRate.corollary_4_6 ψ hψ n B hB (θ - ε / 8) lam hlam hlamn σ hσ
  have hlem := OnlineShadow.LogRate.lemma_4_5 ψ hψ n B hB ε θ lam hε hnε σ hσ
  simp only at hcor hlem
  rw [← hF] at hcor hlem
  unfold measChannel at hcor
  rw [energy_add] at hcor
  refine ⟨?_, ?_, hlem.1, hlem.2⟩
  · rw [t1, t0, Complex.sub_re]; ring
  · rw [t1]; linarith

/-! ### facts about the run, indexed by position -/

section runfacts
variable {n m K : ℕ} {ε lam : ℝ} {adv : Adversary d}

lemma nfl_take_eq_fl (ω : Fin (2 * (m + K)) → Bool) :
    ∀ i ≤ (alg1Run n m K ε lam adv ω).steps.length,
      nfl ((alg1Run n m K ε lam adv ω).steps.take i) = fl ω i
  | 0, _ => by simp [nfl, fl]
  | i + 1, hi => by
    have hI := run_inv1 (n := n) m K ε lam adv ω
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, nfl, List.countP_append,
      ← nfl, nfl_take_eq_fl ω i (by omega)]
    simp only [fl, List.countP_singleton, hI.flag i (by omega)]

lemma meas_some (hK : 1 ≤ K) (ω : Fin (2 * (m + K)) → Bool) (j : ℕ) (p : Matrix (Fin d) (Fin d) ℂ × ℝ)
    (h : meas n m K ε lam adv ω j = some p) :
    fl ω j < K ∧ ShadowTomography.UpperBound.IsEffect p.1 ∧ j < (alg1Run n m K ε lam adv ω).steps.length ∧
      ∃ s : Alg1Step d, (alg1Run n m K ε lam adv ω).steps[j]? = some s ∧ oT s = p := by
  unfold meas at h
  obtain ⟨s, hs, hsp⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hj, hsj⟩ := List.getElem?_eq_some_iff.mp hs
  have h2 := run_inv2' (n := n) m K hK ε lam adv ω
  refine ⟨?_, ?_, hj, s, hs, hsp⟩
  · rw [← nfl_take_eq_fl ω j hj.le]; exact h2.bud j hj
  · rw [← hsp]; exact h2.eff s (hsj ▸ List.getElem_mem hj)

lemma meas_none (ω : Fin (2 * (m + K)) → Bool) (j : ℕ) (h : (alg1Run n m K ε lam adv ω).steps.length ≤ j) :
    meas n m K ε lam adv ω j = none := by
  unfold meas; rw [List.getElem?_eq_none h]; rfl

lemma meas_lt (ω : Fin (2 * (m + K)) → Bool) (j : ℕ) (h : j < (alg1Run n m K ε lam adv ω).steps.length) :
    meas n m K ε lam adv ω j = some (oT ((alg1Run n m K ε lam adv ω).steps[j])) := by
  unfold meas; rw [List.getElem?_eq_getElem h]; rfl

lemma PK_le (ω : Fin (2 * (m + K)) → Bool) :
    ∀ j ≤ (alg1Run n m K ε lam adv ω).steps.length,
      PK n m K ε lam adv ω j = prodSteps ε lam ((alg1Run n m K ε lam adv ω).steps.take j)
  | 0, _ => by simp [PK, prodSteps]
  | j + 1, hj => by
    have hI := run_inv1 (n := n) m K ε lam adv ω
    simp only [PK]
    rw [PK_le ω j (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      prodSteps_append]
    congr 1
    unfold Kr
    rw [meas_lt ω j (by omega)]
    simp only [oT, hI.flag j (by omega)]

lemma PK_ge (ω : Fin (2 * (m + K)) → Bool) : ∀ k,
    PK n m K ε lam adv ω ((alg1Run n m K ε lam adv ω).steps.length + k) =
      (∏ s ∈ Finset.Ico (alg1Run n m K ε lam adv ω).steps.length
          ((alg1Run n m K ε lam adv ω).steps.length + k), (if alg1Bit ω s then (0 : ℂ) else 1)) •
        prodSteps ε lam (alg1Run n m K ε lam adv ω).steps
  | 0 => by
    simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty, one_smul]
    rw [PK_le ω _ le_rfl, List.take_length]
  | k + 1 => by
    rw [← Nat.add_assoc]
    simp only [PK]
    rw [PK_ge ω k, Finset.prod_Ico_succ_top (by omega)]
    unfold Kr
    rw [meas_none ω _ (by omega)]
    split_ifs <;> simp

lemma kraus_eq_PK (ω : Fin (2 * (m + K)) → Bool) (hK : 1 ≤ K) :
    alg1Kraus n m K ε lam adv ω = PK n m K ε lam adv ω (2 * (m + K)) := by
  have hI := run_inv1 (n := n) m K ε lam adv ω
  have hle := run_ptr_le (n := n) m K hK ε lam adv ω
  set L := (alg1Run n m K ε lam adv ω).steps.length with hL
  have hLN : L ≤ 2 * (m + K) := by rw [hL, hI.len]; exact hle
  have e := PK_ge (n := n) (ε := ε) (lam := lam) (adv := adv) ω (2 * (m + K) - L)
  rw [show L + (2 * (m + K) - L) = 2 * (m + K) by omega] at e
  rw [e]
  unfold alg1Kraus
  rw [← hI.kraus]
  congr 1
  rw [← hI.len]
  have h1 : ∀ s : Fin (2 * (m + K)), (if L ≤ s.val ∧ ω s = true then (0 : ℂ) else 1) =
      (fun t : ℕ => if L ≤ t ∧ alg1Bit ω t = true then (0 : ℂ) else 1) s.val := by
    intro s; simp only [alg1Bit, s.isLt, dif_pos]
  rw [Finset.prod_congr rfl (fun s _ => h1 s), Fin.prod_univ_eq_prod_range
    (fun t : ℕ => if L ≤ t ∧ alg1Bit ω t = true then (0 : ℂ) else 1) (2 * (m + K)),
    ← Finset.prod_range_mul_prod_Ico _ hLN]
  rw [Finset.prod_eq_one (fun t ht => by
    have : ¬ (L ≤ t) := by simp at ht; omega
    simp [this]), one_mul]
  refine Finset.prod_congr rfl fun t ht => ?_
  have : L ≤ t := (Finset.mem_Ico.mp ht).1
  simp [this]

/-- the probability of an outcome string is the trace of the final purified state -/
lemma prob_eq (ω : Fin (2 * (m + K)) → Bool) (hK : 1 ≤ K) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (ψ : Fin d × Fin d → ℂ) (hm : marginal ψ = ρ) :
    alg1Prob n m K ε lam adv ρ ω = (sig n m K ε lam adv ψ ω (2 * (m + K))).trace.re := by
  unfold alg1Prob sig
  rw [kraus_eq_PK ω hK]
  set P := PK n m K ε lam adv ω (2 * (m + K))
  congr 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm (lift (r := d) P * Psi ψ n),
    ← Matrix.mul_assoc, ← lift_conjTranspose, ← lift_mul, trace_lift_mul, hm]

/-- bad outcomes, position by position -/
lemma bad_iff (ω : Fin (2 * (m + K)) → Bool) (hK : 1 ≤ K) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    alg1Bad n m K ε lam adv ρ ω ↔ ∃ j < 2 * (m + K), bad n m K ε lam adv ρ ω j := by
  have hI := run_inv1 (n := n) m K ε lam adv ω
  have hle := run_ptr_le (n := n) m K hK ε lam adv ω
  constructor
  · rintro ⟨s, hs, hb⟩
    obtain ⟨j, hj, hsj⟩ := List.mem_iff_getElem.mp hs
    refine ⟨j, by rw [← hI.len] at hle; omega, (s.obs, s.thr), ?_, ?_⟩
    · rw [meas_lt ω j hj, hsj]; rfl
    · rw [← hI.flag j hj, hsj]; exact hb
  · rintro ⟨j, -, p, hp, hb⟩
    unfold meas at hp
    obtain ⟨s, hs, hsp⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨hj, hsj⟩ := List.getElem?_eq_some_iff.mp hs
    refine ⟨s, hsj ▸ List.getElem_mem hj, ?_⟩
    rw [← hI.flag j hj, hsj, ← hsp] at hb
    exact hb

end runfacts

/-! ### the potential -/

section pot
variable (n m K : ℕ) (ε lam : ℝ) (adv : Adversary d) (ψ : Fin d × Fin d → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)

noncomputable def Tj (j : ℕ) (ω : Fin (2 * (m + K)) → Bool) : ℝ := (sig n m K ε lam adv ψ ω j).trace.re

noncomputable def Ej (j : ℕ) (ω : Fin (2 * (m + K)) → Bool) : ℝ := energy ψ n (sig n m K ε lam adv ψ ω j)

def good (j : ℕ) (ω : Fin (2 * (m + K)) → Bool) : Prop := ∀ i < j, ¬ bad n m K ε lam adv ρ ω i

def fbad (j : ℕ) (ω : Fin (2 * (m + K)) → Bool) : Prop :=
  good n m K ε lam adv ρ j ω ∧ bad n m K ε lam adv ρ ω j

open Classical in
noncomputable def Phi (j : ℕ) (ω : Fin (2 * (m + K)) → Bool) : ℝ :=
  if good n m K ε lam adv ρ j ω then
    4608 / ε ^ 2 * Ej n m K ε lam adv ψ j ω +
    4608 / ε ^ 2 * (2 * lam ^ 2 / (n : ℝ) ^ 2) * ((K - fl ω j : ℕ) : ℝ) * Tj n m K ε lam adv ψ j ω +
    2 * Real.exp (-(lam * ε / 16)) * ((2 * (m + K) - j : ℕ) : ℝ) * Tj n m K ε lam adv ψ j ω
  else 0

end pot

section potfacts
variable {n m K : ℕ} {ε lam : ℝ} {adv : Adversary d} {ψ : Fin d × Fin d → ℂ} {ρ : Matrix (Fin d) (Fin d) ℂ}

lemma good_succ (j : ℕ) (ω : Fin (2 * (m + K)) → Bool) :
    good n m K ε lam adv ρ (j + 1) ω ↔ good n m K ε lam adv ρ j ω ∧ ¬ bad n m K ε lam adv ρ ω j := by
  unfold good
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h j (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact h1 i hi
    · subst hi; exact h2

lemma Phi_agree {ω ω' : Fin (2 * (m + K)) → Bool} {j : ℕ} (h : AgreeBelow ω ω' j) :
    Phi n m K ε lam adv ψ ρ j ω' = Phi n m K ε lam adv ψ ρ j ω := by
  unfold Phi Tj Ej
  have hg : good n m K ε lam adv ρ j ω' ↔ good n m K ε lam adv ρ j ω := good_agree ρ h
  rw [sig_agree ψ h, fl_agree j h]
  by_cases hgo : good n m K ε lam adv ρ j ω
  · rw [if_pos hgo, if_pos (hg.mpr hgo)]
  · rw [if_neg hgo, if_neg (fun h' => hgo (hg.mp h'))]

lemma energy_zero' : energy ψ n (0 : Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ) = 0 := by
  unfold energy; simp

lemma trace_psd_nonneg {κ : Type} [Fintype κ] {M : Matrix κ κ ℂ} (h : M.PosSemidef) : 0 ≤ M.trace.re :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

/-- the arithmetic of an inner node, three cases -/
lemma arith_neither (c₁ c₂ c₃ k M E E₀ E₁ T₀ T₁ : ℝ) (h1 : 0 ≤ c₁) (h3 : 0 ≤ c₃)
    (hT0 : 0 ≤ T₀) (hT1 : 0 ≤ T₁) (hE : E₀ + E₁ - E ≤ c₂ * T₁) :
    (c₁ * E₀ + c₁ * c₂ * k * T₀ + c₃ * (M - 1) * T₀) + (c₁ * E₁ + c₁ * c₂ * (k - 1) * T₁ + c₃ * (M - 1) * T₁)
      ≤ c₁ * E + c₁ * c₂ * k * (T₀ + T₁) + c₃ * M * (T₀ + T₁) := by
  have key : c₁ * E + c₁ * c₂ * k * (T₀ + T₁) + c₃ * M * (T₀ + T₁) -
      ((c₁ * E₀ + c₁ * c₂ * k * T₀ + c₃ * (M - 1) * T₀) + (c₁ * E₁ + c₁ * c₂ * (k - 1) * T₁ + c₃ * (M - 1) * T₁))
      = c₁ * (E + c₂ * T₁ - E₀ - E₁) + c₃ * (T₀ + T₁) := by ring
  have : 0 ≤ c₁ * (E + c₂ * T₁ - E₀ - E₁) := mul_nonneg h1 (by linarith)
  have : 0 ≤ c₃ * (T₀ + T₁) := mul_nonneg h3 (by linarith)
  linarith

lemma arith_low (c₁ c₂ c₃ k M E E₀ E₁ T₀ T₁ : ℝ) (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃)
    (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hT1 : 0 ≤ T₁) (hE : E₀ + E₁ - E ≤ c₂ * T₁) (hL : T₁ ≤ c₃ * (T₀ + T₁) + c₁ * E₁) :
    (c₁ * E₀ + c₁ * c₂ * k * T₀ + c₃ * (M - 1) * T₀) + 0 + 0 + T₁
      ≤ c₁ * E + c₁ * c₂ * k * (T₀ + T₁) + c₃ * M * (T₀ + T₁) := by
  have key : c₁ * E + c₁ * c₂ * k * (T₀ + T₁) + c₃ * M * (T₀ + T₁) -
      ((c₁ * E₀ + c₁ * c₂ * k * T₀ + c₃ * (M - 1) * T₀) + 0 + 0 + T₁)
      = c₁ * (E + c₂ * T₁ - E₀ - E₁) + c₁ * c₂ * (k - 1) * T₁ + c₃ * (M - 1) * T₁ +
        (c₃ * (T₀ + T₁) + c₁ * E₁ - T₁) := by ring
  have : 0 ≤ c₁ * (E + c₂ * T₁ - E₀ - E₁) := mul_nonneg h1 (by linarith)
  have : 0 ≤ c₁ * c₂ * (k - 1) * T₁ := mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (by linarith)) hT1
  have : 0 ≤ c₃ * (M - 1) * T₁ := mul_nonneg (mul_nonneg h3 (by linarith)) hT1
  linarith

lemma arith_high (c₁ c₂ c₃ k M E E₀ E₁ T₀ T₁ : ℝ) (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃)
    (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hT0 : 0 ≤ T₀) (hE : E₀ + E₁ - E ≤ c₂ * T₁) (hH : T₀ ≤ c₃ * (T₀ + T₁) + c₁ * E₀) :
    0 + (c₁ * E₁ + c₁ * c₂ * (k - 1) * T₁ + c₃ * (M - 1) * T₁) + T₀ + 0
      ≤ c₁ * E + c₁ * c₂ * k * (T₀ + T₁) + c₃ * M * (T₀ + T₁) := by
  have key : c₁ * E + c₁ * c₂ * k * (T₀ + T₁) + c₃ * M * (T₀ + T₁) -
      (0 + (c₁ * E₁ + c₁ * c₂ * (k - 1) * T₁ + c₃ * (M - 1) * T₁) + T₀ + 0)
      = c₁ * (E + c₂ * T₁ - E₀ - E₁) + c₁ * c₂ * k * T₀ + c₃ * (M - 1) * T₀ +
        (c₃ * (T₀ + T₁) + c₁ * E₀ - T₀) := by ring
  have : 0 ≤ c₁ * (E + c₂ * T₁ - E₀ - E₁) := mul_nonneg h1 (by linarith)
  have : 0 ≤ c₁ * c₂ * k * T₀ := mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (by linarith)) hT0
  have : 0 ≤ c₃ * (M - 1) * T₀ := mul_nonneg (mul_nonneg h3 (by linarith)) hT0
  linarith

open Classical in
lemma Phi_eq (j : ℕ) (ω : Fin (2 * (m + K)) → Bool) :
    Phi n m K ε lam adv ψ ρ j ω =
      if good n m K ε lam adv ρ j ω then
        4608 / ε ^ 2 * Ej n m K ε lam adv ψ j ω +
        4608 / ε ^ 2 * (2 * lam ^ 2 / (n : ℝ) ^ 2) * ((K - fl ω j : ℕ) : ℝ) * Tj n m K ε lam adv ψ j ω +
        2 * Real.exp (-(lam * ε / 16)) * ((2 * (m + K) - j : ℕ) : ℝ) * Tj n m K ε lam adv ψ j ω
      else 0 := by
  unfold Phi; rfl

open Classical in
/-- the node inequality, for the two strings that differ exactly at position `j` -/
theorem node_aux (hε : 0 < ε) (hK : 1 ≤ K) (hlam : 0 < lam) (hlamn : lam ≤ n)
    (hnε : 4608 < (n : ℝ) * ε ^ 2) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (hm : marginal ψ = ρ)
    (j : ℕ) (hj : j < 2 * (m + K)) (ω₀ ω₁ : Fin (2 * (m + K)) → Bool) (hag : AgreeBelow ω₀ ω₁ j)
    (hb0 : alg1Bit ω₀ j = false) (hb1 : alg1Bit ω₁ j = true) :
    Phi n m K ε lam adv ψ ρ (j + 1) ω₀ + Phi n m K ε lam adv ψ ρ (j + 1) ω₁ +
      (if fbad n m K ε lam adv ρ j ω₀ then Tj n m K ε lam adv ψ (j + 1) ω₀ else 0) +
      (if fbad n m K ε lam adv ρ j ω₁ then Tj n m K ε lam adv ψ (j + 1) ω₁ else 0) ≤
      Phi n m K ε lam adv ψ ρ j ω₀ := by
  have hσ1 : sig n m K ε lam adv ψ ω₁ j = sig n m K ε lam adv ψ ω₀ j := sig_agree ψ hag
  have hm1 : meas n m K ε lam adv ω₁ j = meas n m K ε lam adv ω₀ j := meas_agree hag
  have hfl1 : fl ω₁ j = fl ω₀ j := fl_agree j hag
  have hg1 : good n m K ε lam adv ρ j ω₁ ↔ good n m K ε lam adv ρ j ω₀ := good_agree ρ hag
  have hfl0' : fl ω₀ (j + 1) = fl ω₀ j := by simp [fl, hb0]
  have hfl1' : fl ω₁ (j + 1) = fl ω₀ j + 1 := by simp [fl, hb1, hfl1]
  set σ := sig n m K ε lam adv ψ ω₀ j with hσdef
  have hs0 : sig n m K ε lam adv ψ ω₀ (j + 1) =
      lift (r := d) (Kr n m K ε lam adv ω₀ j) * σ * (lift (r := d) (Kr n m K ε lam adv ω₀ j))ᴴ :=
    sig_succ ψ ω₀ j
  have hs1 : sig n m K ε lam adv ψ ω₁ (j + 1) =
      lift (r := d) (Kr n m K ε lam adv ω₁ j) * σ * (lift (r := d) (Kr n m K ε lam adv ω₁ j))ᴴ := by
    rw [sig_succ, hσ1]
  set c₁ : ℝ := 4608 / ε ^ 2 with hc₁
  set c₂ : ℝ := 2 * lam ^ 2 / (n : ℝ) ^ 2 with hc₂
  set c₃ : ℝ := 2 * Real.exp (-(lam * ε / 16)) with hc₃
  have h1 : 0 ≤ c₁ := by positivity
  have h2 : 0 ≤ c₂ := by positivity
  have h3 : 0 ≤ c₃ := by positivity
  have hTσ : 0 ≤ σ.trace.re := trace_psd_nonneg (sig_psd ψ ω₀ j)
  rw [Phi_eq, Phi_eq, Phi_eq]
  simp only [Tj, Ej, hfl0', hfl1', hσ1, ← hσdef]
  by_cases hg : good n m K ε lam adv ρ j ω₀
  swap
  · have hg1' : ¬ good n m K ε lam adv ρ j ω₁ := fun h => hg (hg1.mp h)
    have hg0s : ¬ good n m K ε lam adv ρ (j + 1) ω₀ := fun h => hg ((good_succ j ω₀).mp h).1
    have hg1s : ¬ good n m K ε lam adv ρ (j + 1) ω₁ := fun h => hg1' ((good_succ j ω₁).mp h).1
    have hf0 : ¬ fbad n m K ε lam adv ρ j ω₀ := fun h => hg h.1
    have hf1 : ¬ fbad n m K ε lam adv ρ j ω₁ := fun h => hg1' h.1
    rw [if_neg hg0s, if_neg hg1s, if_neg hf0, if_neg hf1, if_neg hg]; simp
  rw [if_pos hg]
  set k : ℝ := ((K - fl ω₀ j : ℕ) : ℝ) with hk
  set M : ℝ := ((2 * (m + K) - j : ℕ) : ℝ) with hM
  have hMs : ((2 * (m + K) - (j + 1) : ℕ) : ℝ) = M - 1 := by
    rw [hM, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hM1 : 1 ≤ M := by
    rw [hM]; exact_mod_cast (show 1 ≤ 2 * (m + K) - j by omega)
  rw [hMs]
  rcases hmeas : meas n m K ε lam adv ω₀ j with _ | ⟨B, θ⟩
  · -- no measurement at position `j`
    have hK0 : Kr n m K ε lam adv ω₀ j = 1 := by unfold Kr; rw [hmeas]; simp [hb0]
    have hK1 : Kr n m K ε lam adv ω₁ j = 0 := by unfold Kr; rw [hm1, hmeas]; simp [hb1]
    have hnb0 : ¬ bad n m K ε lam adv ρ ω₀ j := by unfold bad; rw [hmeas]; simp
    have hnb1 : ¬ bad n m K ε lam adv ρ ω₁ j := by unfold bad; rw [hm1, hmeas]; simp
    have hg0s : good n m K ε lam adv ρ (j + 1) ω₀ := (good_succ j ω₀).mpr ⟨hg, hnb0⟩
    have hg1s : good n m K ε lam adv ρ (j + 1) ω₁ := (good_succ j ω₁).mpr ⟨hg1.mpr hg, hnb1⟩
    have hf0 : ¬ fbad n m K ε lam adv ρ j ω₀ := fun h => hnb0 h.2
    have hf1 : ¬ fbad n m K ε lam adv ρ j ω₁ := fun h => hnb1 h.2
    rw [if_pos hg0s, if_pos hg1s, if_neg hf0, if_neg hf1, hs0, hs1, hK0, hK1, lift_one, lift_zero]
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.zero_mul,
      Matrix.trace_zero, Complex.zero_re, energy_zero', mul_zero, add_zero]
    have : 0 ≤ c₃ * σ.trace.re := mul_nonneg h3 hTσ
    nlinarith
  · -- a soft binary measurement at position `j`
    obtain ⟨hflK, hBeff, -, -⟩ := meas_some hK ω₀ j (B, θ) hmeas
    have hK0 : Kr n m K ε lam adv ω₀ j = softKraus n ε lam θ B false := by unfold Kr; rw [hmeas]; simp [hb0]
    have hK1 : Kr n m K ε lam adv ω₁ j = softKraus n ε lam θ B true := by unfold Kr; rw [hm1, hmeas]; simp [hb1]
    obtain ⟨qT, qE, qL, qH⟩ := quantum_node n ε lam hε hlam hlamn hnε ψ hψ B θ hBeff σ (sig_psd ψ ω₀ j)
    rw [hm] at qL qH
    have hb0iff : bad n m K ε lam adv ρ ω₀ j ↔ IsHighTest ρ B θ := by
      unfold bad; rw [hmeas]; simp [hb0]
    have hb1iff : bad n m K ε lam adv ρ ω₁ j ↔ IsLowTest ρ B θ ε := by
      unfold bad; rw [hm1, hmeas]; simp [hb1]
    rw [hs0, hs1, hK0, hK1]
    set S0 := lift (r := d) (softKraus n ε lam θ B false)
    set S1 := lift (r := d) (softKraus n ε lam θ B true)
    have hP0 : 0 ≤ (S0 * σ * S0ᴴ).trace.re := trace_psd_nonneg ((sig_psd ψ ω₀ j).mul_mul_conjTranspose_same S0)
    have hP1 : 0 ≤ (S1 * σ * S1ᴴ).trace.re := trace_psd_nonneg ((sig_psd ψ ω₀ j).mul_mul_conjTranspose_same S1)
    have hk1 : 1 ≤ k := by rw [hk]; exact_mod_cast (show 1 ≤ K - fl ω₀ j by omega)
    have hks : ((K - (fl ω₀ j + 1) : ℕ) : ℝ) = k - 1 := by
      rw [hk, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hks]
    have hσT : σ.trace.re = (S0 * σ * S0ᴴ).trace.re + (S1 * σ * S1ᴴ).trace.re := qT.symm
    rw [hσT]
    rw [hσT] at qL qH
    by_cases hlow : IsLowTest ρ B θ ε
    · have hnh : ¬ IsHighTest ρ B θ := by
        unfold IsLowTest at hlow; unfold IsHighTest; intro h; linarith
      have hg0s : good n m K ε lam adv ρ (j + 1) ω₀ := (good_succ j ω₀).mpr ⟨hg, fun h => hnh (hb0iff.mp h)⟩
      have hg1s : ¬ good n m K ε lam adv ρ (j + 1) ω₁ := fun h => ((good_succ j ω₁).mp h).2 (hb1iff.mpr hlow)
      have hf0 : ¬ fbad n m K ε lam adv ρ j ω₀ := fun h => hnh (hb0iff.mp h.2)
      have hf1 : fbad n m K ε lam adv ρ j ω₁ := ⟨hg1.mpr hg, hb1iff.mpr hlow⟩
      rw [if_pos hg0s, if_neg hg1s, if_neg hf0, if_pos hf1]
      exact arith_low c₁ c₂ c₃ k M _ _ _ _ _ h1 h2 h3 hk1 hM1 hP1 qE (qL hlow)
    · by_cases hhigh : IsHighTest ρ B θ
      · have hg0s : ¬ good n m K ε lam adv ρ (j + 1) ω₀ := fun h => ((good_succ j ω₀).mp h).2 (hb0iff.mpr hhigh)
        have hg1s : good n m K ε lam adv ρ (j + 1) ω₁ :=
          (good_succ j ω₁).mpr ⟨hg1.mpr hg, fun h => hlow (hb1iff.mp h)⟩
        have hf0 : fbad n m K ε lam adv ρ j ω₀ := ⟨hg, hb0iff.mpr hhigh⟩
        have hf1 : ¬ fbad n m K ε lam adv ρ j ω₁ := fun h => hlow (hb1iff.mp h.2)
        rw [if_neg hg0s, if_pos hg1s, if_pos hf0, if_neg hf1]
        exact arith_high c₁ c₂ c₃ k M _ _ _ _ _ h1 h2 h3 hk1 hM1 hP0 qE (qH hhigh)
      · have hg0s : good n m K ε lam adv ρ (j + 1) ω₀ :=
          (good_succ j ω₀).mpr ⟨hg, fun h => hhigh (hb0iff.mp h)⟩
        have hg1s : good n m K ε lam adv ρ (j + 1) ω₁ :=
          (good_succ j ω₁).mpr ⟨hg1.mpr hg, fun h => hlow (hb1iff.mp h)⟩
        have hf0 : ¬ fbad n m K ε lam adv ρ j ω₀ := fun h => hhigh (hb0iff.mp h.2)
        have hf1 : ¬ fbad n m K ε lam adv ρ j ω₁ := fun h => hlow (hb1iff.mp h.2)
        rw [if_pos hg0s, if_pos hg1s, if_neg hf0, if_neg hf1, add_zero, add_zero]
        exact arith_neither c₁ c₂ c₃ k M _ _ _ _ _ h1 h3 hP0 hP1 qE

theorem compl_aux (hε : 0 < ε) (hK : 1 ≤ K) (hlam : 0 < lam) (hlamn : lam ≤ n)
    (hnε : 4608 < (n : ℝ) * ε ^ 2) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (j : ℕ) (ω₀ ω₁ : Fin (2 * (m + K)) → Bool) (hag : AgreeBelow ω₀ ω₁ j)
    (hb0 : alg1Bit ω₀ j = false) (hb1 : alg1Bit ω₁ j = true) :
    Tj n m K ε lam adv ψ (j + 1) ω₀ + Tj n m K ε lam adv ψ (j + 1) ω₁ = Tj n m K ε lam adv ψ j ω₀ := by
  have hσ1 : sig n m K ε lam adv ψ ω₁ j = sig n m K ε lam adv ψ ω₀ j := sig_agree ψ hag
  have hm1 : meas n m K ε lam adv ω₁ j = meas n m K ε lam adv ω₀ j := meas_agree hag
  unfold Tj
  rw [sig_succ, sig_succ, hσ1]
  rcases hmeas : meas n m K ε lam adv ω₀ j with _ | ⟨B, θ⟩
  · have hK0 : Kr n m K ε lam adv ω₀ j = 1 := by unfold Kr; rw [hmeas]; simp [hb0]
    have hK1 : Kr n m K ε lam adv ω₁ j = 0 := by unfold Kr; rw [hm1, hmeas]; simp [hb1]
    rw [hK0, hK1, lift_one, lift_zero]; simp
  · obtain ⟨-, hBeff, -, -⟩ := meas_some hK ω₀ j (B, θ) hmeas
    have hK0 : Kr n m K ε lam adv ω₀ j = softKraus n ε lam θ B false := by unfold Kr; rw [hmeas]; simp [hb0]
    have hK1 : Kr n m K ε lam adv ω₁ j = softKraus n ε lam θ B true := by unfold Kr; rw [hm1, hmeas]; simp [hb1]
    rw [hK0, hK1]
    exact (quantum_node n ε lam hε hlam hlamn hnε ψ hψ B θ hBeff _ (sig_psd ψ ω₀ j)).1

end potfacts

open Classical in
/-- **Lemma 4.7**, in the internal notation. -/
theorem lemma47 (n m K : ℕ) (ε lam : ℝ) (hε : 0 < ε) (hK : 1 ≤ K)
    (hlam : 0 < lam) (hlamn : lam ≤ n) (hnε : 4608 < (n : ℝ) * ε ^ 2)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (adv : Adversary d) :
    (∑ ω : Fin (2 * (m + K)) → Bool,
        if alg1Bad n m K ε lam adv ρ ω then alg1Prob n m K ε lam adv ρ ω else 0) ≤
      9216 * lam ^ 2 * K / ((n : ℝ) ^ 2 * ε ^ 2) + 4 * (m + K) * Real.exp (-(lam * ε / 16)) := by
  obtain ⟨ψ, hψ, hm⟩ := purif ρ hρ
  set N := 2 * (m + K) with hN
  -- node inequality for every string
  have hnode : ∀ j < N, ∀ ω : Fin N → Bool,
      Phi n m K ε lam adv ψ ρ (j + 1) ω + Phi n m K ε lam adv ψ ρ (j + 1) (flp j ω) +
        (if fbad n m K ε lam adv ρ j ω then Tj n m K ε lam adv ψ (j + 1) ω else 0) +
        (if fbad n m K ε lam adv ρ j (flp j ω) then Tj n m K ε lam adv ψ (j + 1) (flp j ω) else 0) ≤
        Phi n m K ε lam adv ψ ρ j ω := by
    intro j hj ω
    have hbf : alg1Bit (flp j ω) j = !alg1Bit ω j := by rw [bit_flip]; simp [hj]
    have hag : AgreeBelow ω (flp j ω) j := agree_flip j j le_rfl ω
    rcases hb : alg1Bit ω j
    · exact node_aux hε hK hlam hlamn hnε hψ hm j hj ω (flp j ω) hag hb (by rw [hbf, hb]; rfl)
    · have := node_aux (adv := adv) hε hK hlam hlamn hnε hψ hm j hj (flp j ω) ω hag.symm
        (by rw [hbf, hb]; rfl) hb
      rw [Phi_agree hag] at this
      linarith
  have hcompl : ∀ j < N, ∀ ω : Fin N → Bool,
      Tj n m K ε lam adv ψ (j + 1) ω + Tj n m K ε lam adv ψ (j + 1) (flp j ω) = Tj n m K ε lam adv ψ j ω := by
    intro j hj ω
    have hbf : alg1Bit (flp j ω) j = !alg1Bit ω j := by rw [bit_flip]; simp [hj]
    have hag : AgreeBelow ω (flp j ω) j := agree_flip j j le_rfl ω
    rcases hb : alg1Bit ω j
    · exact compl_aux hε hK hlam hlamn hnε hψ j ω (flp j ω) hag hb (by rw [hbf, hb]; rfl)
    · have := compl_aux (adv := adv) hε hK hlam hlamn hnε hψ j (flp j ω) ω hag.symm (by rw [hbf, hb]; rfl) hb
      have h2 : Tj n m K ε lam adv ψ j (flp j ω) = Tj n m K ε lam adv ψ j ω := by
        unfold Tj; rw [sig_agree ψ hag]
      linarith
  have hfb : ∀ j l, j < l → ∀ ω : Fin N → Bool,
      (fbad n m K ε lam adv ρ j (flp l ω) ↔ fbad n m K ε lam adv ρ j ω) := by
    intro j l hjl ω
    have hag : AgreeBelow ω (flp l ω) (j + 1) := agree_flip l (j + 1) (by omega) ω
    unfold fbad good
    rw [good_agree ρ (agree_mono hag (Nat.le_succ j)), bad_agree ρ hag]
  have hNN : ∀ ω : Fin N → Bool, 0 ≤ Phi n m K ε lam adv ψ ρ N ω := by
    intro ω
    rw [Phi_eq]
    split_ifs
    · have hE := energy_nonneg ψ hψ (sig_psd (n := n) (m := m) (K := K) (ε := ε) (lam := lam) (adv := adv) ψ ω N)
      have hT := trace_psd_nonneg (sig_psd (n := n) (m := m) (K := K) (ε := ε) (lam := lam) (adv := adv) ψ ω N)
      unfold Ej Tj
      have : (0 : ℝ) ≤ 4608 / ε ^ 2 := by positivity
      have : (0 : ℝ) ≤ 2 * lam ^ 2 / (n : ℝ) ^ 2 := by positivity
      have : (0 : ℝ) ≤ 2 * Real.exp (-(lam * ε / 16)) := by positivity
      have : (0 : ℝ) ≤ ((K - fl ω N : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ ((2 * (m + K) - N : ℕ) : ℝ) := Nat.cast_nonneg _
      positivity
    · exact le_rfl
  have hpot := L47C.potential (Phi n m K ε lam adv ψ ρ) (Tj n m K ε lam adv ψ) (fbad n m K ε lam adv ρ)
    hnode hcompl hfb hNN
  -- the initial potential
  have hΦ0 : ∀ ω : Fin N → Bool, Phi n m K ε lam adv ψ ρ 0 ω =
      4608 / ε ^ 2 * (2 * lam ^ 2 / (n : ℝ) ^ 2) * K + 2 * Real.exp (-(lam * ε / 16)) * N := by
    intro ω
    rw [Phi_eq, if_pos (show good n m K ε lam adv ρ 0 ω from fun i hi => absurd hi (Nat.not_lt_zero i))]
    simp only [Ej, Tj, sig_zero, energy_Psi ψ hψ, Psi_trace ψ hψ, fl, Nat.sub_zero, Complex.one_re]
    ring
  have hsum0 : ∑ ω : Fin N → Bool, Phi n m K ε lam adv ψ ρ 0 ω =
      2 ^ N * (4608 / ε ^ 2 * (2 * lam ^ 2 / (n : ℝ) ^ 2) * K + 2 * Real.exp (-(lam * ε / 16)) * N) := by
    simp only [hΦ0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  -- the bad probability, by first bad position
  have hsum : ∀ ω : Fin N → Bool,
      (if alg1Bad n m K ε lam adv ρ ω then alg1Prob n m K ε lam adv ρ ω else 0) =
        ∑ j ∈ Finset.range N, (if fbad n m K ε lam adv ρ j ω then Tj n m K ε lam adv ψ N ω else 0) := by
    intro ω
    by_cases hb : alg1Bad n m K ε lam adv ρ ω
    · rw [if_pos hb]
      have hex : ∃ j, j < N ∧ bad n m K ε lam adv ρ ω j := (bad_iff ω hK ρ).mp hb
      set j₀ := Nat.find hex with hj₀
      have hj₀s : j₀ < N ∧ bad n m K ε lam adv ρ ω j₀ := Nat.find_spec hex
      have hmin : ∀ i < j₀, ¬ bad n m K ε lam adv ρ ω i := fun i hi hbi =>
        Nat.find_min hex hi ⟨by omega, hbi⟩
      rw [Finset.sum_eq_single j₀]
      · rw [if_pos ⟨hmin, hj₀s.2⟩, prob_eq ω hK ρ ψ hm]; rfl
      · intro j _ hj
        rw [if_neg]
        rintro ⟨hg, hbj⟩
        rcases Nat.lt_or_gt_of_ne hj with h | h
        · exact hmin j h hbj
        · exact hg j₀ h hj₀s.2
      · intro h; exact absurd (Finset.mem_range.mpr hj₀s.1) h
    · rw [if_neg hb]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      rintro ⟨-, hbj⟩
      exact hb ((bad_iff ω hK ρ).mpr ⟨j, Finset.mem_range.mp hj, hbj⟩)
  rw [Finset.sum_congr rfl (fun ω _ => hsum ω)]
  refine le_trans hpot ?_
  rw [hsum0, ← mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul]
  have hn : (n : ℝ) ≠ 0 := by
    intro h; rw [h] at hnε; simp at hnε; linarith
  have hε' : ε ≠ 0 := hε.ne'
  rw [hN]; push_cast
  apply le_of_eq
  field_simp
  ring

end L47D



namespace L12

open L47C

/-- marginalisation over later bits, for vector-valued functions -/
lemma margM {N : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V] (Q : ℕ → (Fin N → Bool) → V)
    (hc : ∀ j < N, ∀ ω, Q (j + 1) ω + Q (j + 1) (flp j ω) = Q j ω) :
    ∀ k, k ≤ N → ∑ ω, Q k ω = ((1 / 2 : ℝ) ^ k) • ∑ ω, Q 0 ω := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hs : ∑ ω, Q (k + 1) ω = ∑ ω, Q (k + 1) (flp k ω) := by
      let e : (Fin N → Bool) ≃ (Fin N → Bool) := ⟨flp k, flp k, flip_flip k, flip_flip k⟩
      exact (Equiv.sum_comp e (fun ω => Q (k + 1) ω)).symm
    have h2 : ∑ ω, Q k ω = ∑ ω, Q (k + 1) ω + ∑ ω, Q (k + 1) ω := by
      conv_rhs => arg 2; rw [hs]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun ω _ => (hc k (by omega) ω).symm)
    have h3 : ∑ ω, Q (k + 1) ω = (1 / 2 : ℝ) • ∑ ω, Q k ω := by
      rw [h2, ← two_smul ℝ (∑ ω, Q (k + 1) ω), smul_smul]; norm_num
    rw [h3, h1, smul_smul, pow_succ, mul_comm]

/-- product of position-wise Kraus operators (latest on the left) -/
noncomputable def PKg {N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (Kq : (Fin N → Bool) → ℕ → Matrix κ κ ℂ) (o : Fin N → Bool) : ℕ → Matrix κ κ ℂ
  | 0 => 1
  | j + 1 => Kq o j * PKg Kq o j

lemma PKg_dep {N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (Kq : (Fin N → Bool) → ℕ → Matrix κ κ ℂ)
    (hdep : ∀ q l, q < l → ∀ o, Kq (flp l o) q = Kq o q) (l : ℕ) (o : Fin N → Bool) :
    ∀ j, j ≤ l → PKg Kq (flp l o) j = PKg Kq o j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [PKg]; rw [hdep j l (by omega) o, PKg_dep Kq hdep l o j (by omega)]

/-- a sequence of complete binary instruments, each depending only on earlier outcomes,
is a complete instrument -/
theorem seq_complete {N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (Kq : (Fin N → Bool) → ℕ → Matrix κ κ ℂ)
    (hpair : ∀ q < N, ∀ o, (Kq o q)ᴴ * Kq o q + (Kq (flp q o) q)ᴴ * Kq (flp q o) q = 1)
    (hdep : ∀ q l, q < l → ∀ o, Kq (flp l o) q = Kq o q) :
    ∑ o, (PKg Kq o N)ᴴ * PKg Kq o N = 1 := by
  have hc : ∀ j < N, ∀ ω, (fun j ω => (PKg Kq ω j)ᴴ * PKg Kq ω j) (j + 1) ω +
      (fun j ω => (PKg Kq ω j)ᴴ * PKg Kq ω j) (j + 1) (flp j ω) =
      (fun j ω => (PKg Kq ω j)ᴴ * PKg Kq ω j) j ω := by
    intro j hj ω
    simp only [PKg]
    rw [PKg_dep Kq hdep j ω j le_rfl, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Kq ω j)ᴴ, ← Matrix.mul_assoc (Kq (flp j ω) j)ᴴ,
      ← Matrix.mul_add, ← Matrix.add_mul, hpair j hj ω, Matrix.one_mul]
  have := margM (fun j ω => (PKg Kq ω j)ᴴ * PKg Kq ω j) hc N le_rfl
  rw [this]
  simp only [PKg, Matrix.conjTranspose_one, Matrix.mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [← mul_pow]; norm_num

end L12


namespace L12

open L47 L47A L47C L47D

variable {d : ℕ}

lemma effect_zero : ShadowTomography.UpperBound.IsEffect (0 : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩

section defs
variable (n K : ℕ) (ε lam : ℝ)

/-- one round of Algorithm 1 with the observable `A` given -/
noncomputable def roundA (A : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (o : Fin N → Bool) (st : Alg1State d n) :
    Alg1State d n :=
  if st.failed then { st with transcript := st.transcript ++ [(A, 1 / 2)] }
  else { (alg1Loop n K ε lam o A (K + 1) st).1 with
    transcript := (alg1Loop n K ε lam o A (K + 1) st).1.transcript ++
      [(A, if (alg1Loop n K ε lam o A (K + 1) st).1.failed then 1 / 2 else (alg1Loop n K ε lam o A (K + 1) st).2)] }

/-- the answer announced in that round -/
noncomputable def ansA (A : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (o : Fin N → Bool) (st : Alg1State d n) : ℝ :=
  if st.failed then 1 / 2
  else if (alg1Loop n K ε lam o A (K + 1) st).1.failed then 1 / 2 else (alg1Loop n K ε lam o A (K + 1) st).2

/-- the adversary read off a history -/
noncomputable def advH {N : ℕ} (h : List (Matrix (Fin d) (Fin d) ℂ × (Fin N → Bool))) : Adversary d := by
  classical
  exact ⟨fun T => if ShadowTomography.UpperBound.IsEffect (((h[T.length]?).map Prod.fst).getD 0) then
      ((h[T.length]?).map Prod.fst).getD 0 else 0,
    fun T => by split_ifs with hA; exacts [hA, effect_zero]⟩

/-- the outcome string of the last round (all bits read so far) -/
def wHist {N : ℕ} (h : List (Matrix (Fin d) (Fin d) ℂ × (Fin N → Bool))) : Fin N → Bool :=
  ((h.getLast?).map Prod.snd).getD (fun _ => false)

/-- the internal state of Algorithm 1 reconstructed from a history -/
noncomputable def stH {N : ℕ} (h : List (Matrix (Fin d) (Fin d) ℂ × (Fin N → Bool))) : Alg1State d n :=
  (List.range h.length).foldl (fun st _ => alg1Round n K ε lam (advH h) (wHist h) st) st0

/-- position-wise Kraus operators of the round instrument -/
noncomputable def KqP {N : ℕ} (h : List (Matrix (Fin d) (Fin d) ℂ × (Fin N → Bool)))
    (A : Matrix (Fin d) (Fin d) ℂ) (o : Fin N → Bool) (q : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  if q < (stH n K ε lam h).ptr then (if alg1Bit o q = alg1Bit (wHist h) q then 1 else 0)
  else match ((roundA n K ε lam A o (stH n K ε lam h)).steps[q]?).map oT with
    | some p => softKraus n ε lam p.2 p.1 (alg1Bit o q)
    | none => if alg1Bit o q then 0 else 1

end defs

section lemmas
variable {n K : ℕ} {ε lam : ℝ}

lemma round_eq_roundA (adv : Adversary d) {N : ℕ} (o : Fin N → Bool) (st : Alg1State d n) :
    alg1Round n K ε lam adv o st = roundA n K ε lam (adv.obs st.transcript) o st := by
  unfold alg1Round roundA
  by_cases h : st.failed = true
  · simp only [h, if_true]
  · simp [h]

lemma pass_transcript (A : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (o : Fin N → Bool) (st : Alg1State d n) :
    (alg1Pass n K ε lam o A st).1.transcript = st.transcript := by
  rw [pass_eq]
  unfold Fin3 R2 R1 alg1Measure
  split_ifs <;> (try split) <;> rfl

lemma loop_transcript (A : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (o : Fin N → Bool) (f : ℕ) :
    ∀ st : Alg1State d n, (alg1Loop n K ε lam o A f st).1.transcript = st.transcript := by
  induction f with
  | zero => intro st; rfl
  | succ f ih =>
    intro st
    simp only [alg1Loop]
    split_ifs
    · exact pass_transcript A o st
    · rw [ih, pass_transcript]

lemma roundA_transcript (A : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (o : Fin N → Bool) (st : Alg1State d n) :
    (roundA n K ε lam A o st).transcript = st.transcript ++ [(A, ansA n K ε lam A o st)] := by
  unfold roundA ansA
  by_cases h : st.failed = true
  · simp only [h, if_true]
  · simp only [h, Bool.false_eq_true, if_false, loop_transcript]

theorem good_roundA {N : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    GoodF ε lam (N := N) (fun o st => (roundA n K ε lam A o st, ())) :=
  GoodF.congr (GoodF.ite (fun st => st.failed = true)
    (GoodF.pure (fun st => ({ st with transcript := st.transcript ++ [(A, 1 / 2)] }, ()))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (GoodF.bind (good_loop K ε lam A (K + 1))
      (fun st0 v => GoodF.pure (fun st => ({ st with transcript := st.transcript ++
          [(A, if st.failed then 1 / 2 else v)] }, ()))
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)))) (fun o st => by
    unfold roundA
    by_cases h : st.failed = true
    · simp only [h, if_true]
    · simp only [h]; rfl)

lemma loop_obs {N : ℕ} (o : Fin N → Bool) (A : Matrix (Fin d) (Fin d) ℂ) (f : ℕ) : ∀ st : Alg1State d n,
    ∃ l : List (Alg1Step d), (alg1Loop n K ε lam o A f st).1.steps = st.steps ++ l ∧
      ∀ s ∈ l, s.obs = A ∨ s.obs = 1 - A := by
  induction f with
  | zero => intro st; exact ⟨[], by simp [alg1Loop], by simp⟩
  | succ f ih =>
    intro st
    obtain ⟨l1, h1, -, -, hobs1, -⟩ := pass_shape K ε lam o A st
    simp only [alg1Loop]
    split_ifs
    · exact ⟨l1, h1, hobs1⟩
    · obtain ⟨l2, h2, hobs2⟩ := ih (alg1Pass n K ε lam o A st).1
      refine ⟨l1 ++ l2, by rw [h2, h1, List.append_assoc], fun s hs => ?_⟩
      rcases List.mem_append.mp hs with h | h
      exacts [hobs1 s h, hobs2 s h]

lemma roundA_obs (A : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (o : Fin N → Bool) (st : Alg1State d n) :
    ∃ l : List (Alg1Step d), (roundA n K ε lam A o st).steps = st.steps ++ l ∧
      ∀ s ∈ l, s.obs = A ∨ s.obs = 1 - A := by
  unfold roundA
  by_cases h : st.failed = true
  · simp only [h, if_true]; exact ⟨[], by simp, by simp⟩
  · simp only [h, Bool.false_eq_true, if_false]
    exact loop_obs o A (K + 1) st

end lemmas

end L12


namespace L12

open L47 L47A L47C L47D

variable {d : ℕ}

section compl
variable {n K : ℕ} {ε lam : ℝ}

lemma softKraus_true (θ : ℝ) (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsSelfAdjoint B) :
    softKraus n ε lam θ B true = cfc Real.sqrt (cfc (logistic (θ - ε / 8) lam) (liftObs n B)) := by
  unfold softKraus
  simp only [if_true]
  exact sqrt_comp _ (liftObs_sa B hB) _ (logistic_cont _ _)

lemma softKraus_false (θ : ℝ) (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsSelfAdjoint B) :
    softKraus n ε lam θ B false = cfc Real.sqrt (1 - cfc (logistic (θ - ε / 8) lam) (liftObs n B)) := by
  unfold softKraus
  simp only [Bool.false_eq_true, if_false]
  rw [one_sub_cfc _ (liftObs_sa B hB) _ (logistic_cont _ _)]
  exact sqrt_comp _ (liftObs_sa B hB) _ (continuous_const.sub (logistic_cont _ _))

lemma softKraus_pair (θ : ℝ) (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsSelfAdjoint B) (b : Bool) :
    (softKraus n ε lam θ B b)ᴴ * softKraus n ε lam θ B b +
      (softKraus n ε lam θ B (!b))ᴴ * softKraus n ε lam θ B (!b) = 1 := by
  obtain ⟨q1, q0, h1, h0⟩ := kraus_sq (liftObs n B) (liftObs_sa B hB) _ (logistic_cont (θ - ε / 8) lam)
    (logistic_nonneg _ _) (logistic_le_one _ _)
  cases b
  · simp only [Bool.not_false]
    rw [softKraus_false θ B hB, softKraus_true θ B hB, h1, h0, q1, q0]; abel
  · simp only [Bool.not_true]
    rw [softKraus_false θ B hB, softKraus_true θ B hB, h1, h0, q1, q0]; abel

lemma stH_inv1 {N : ℕ} (h : List (Matrix (Fin d) (Fin d) ℂ × (Fin N → Bool))) :
    Inv1 ε lam (wHist h) (stH n K ε lam h) :=
  (good_run (n := n) (N := N) K ε lam (advH h) h.length).inv (wHist h) st0
    ⟨rfl, fun i hi => by simp [st0] at hi, by simp [st0, prodSteps]⟩

lemma roundA_prefix (A : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (st : Alg1State d n)
    (hlen : st.steps.length = st.ptr) (o o' : Fin N → Bool) (q : ℕ) (hq : st.ptr ≤ q)
    (hag : AgreeBelow o o' q) :
    ((roundA n K ε lam A o' st).steps[q]?).map oT = ((roundA n K ε lam A o st).steps[q]?).map oT := by
  have hG := good_roundA (n := n) (K := K) (ε := ε) (lam := lam) (N := N) A
  by_cases hp : (roundA n K ε lam A o st).ptr ≤ q
  · have := hG.loc o o' st q hag hp
    simp only [Prod.mk.injEq, and_true] at this
    rw [this]
  · push Not at hp
    exact hG.cross o o' st q hag hq hp hlen

theorem kq_complete {N : ℕ} (h : List (Matrix (Fin d) (Fin d) ℂ × (Fin N → Bool)))
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A) :
    ∑ o, (PKg (KqP n K ε lam h A) o N)ᴴ * PKg (KqP n K ε lam h A) o N = 1 := by
  have hlen := (stH_inv1 (n := n) (K := K) (ε := ε) (lam := lam) h).len
  set st := stH n K ε lam h with hst
  apply seq_complete
  · intro q hq o
    have hbf : alg1Bit (flp q o) q = !alg1Bit o q := by rw [bit_flip]; simp [hq]
    unfold KqP
    rw [← hst, hbf]
    by_cases hq0 : q < st.ptr
    · simp only [hq0, if_true]
      cases alg1Bit o q <;> cases alg1Bit (wHist h) q <;> simp
    · simp only [hq0, if_false]
      rw [roundA_prefix A st hlen o (flp q o) q (by omega) (agree_flip q q le_rfl o)]
      rcases hmo : ((roundA n K ε lam A o st).steps[q]?).map oT with _ | ⟨B, θ⟩
      · cases alg1Bit o q <;> simp
      · obtain ⟨s, hs, hsp⟩ := Option.map_eq_some_iff.mp hmo
        obtain ⟨hql, hsq⟩ := List.getElem?_eq_some_iff.mp hs
        obtain ⟨l, hl, hobs⟩ := roundA_obs (n := n) (K := K) (ε := ε) (lam := lam) A o st
        have hB : IsSelfAdjoint B := by
          have hmem : s ∈ l := by
            have : (roundA n K ε lam A o st).steps[q]'hql = l[q - st.steps.length]'(by
                have := congrArg List.length hl; simp at this; omega) := by
              simp only [hl]; rw [List.getElem_append_right (by omega)]
            rw [← hsq, this]; exact List.getElem_mem _
          have hBs : B = s.obs := by have := congrArg Prod.fst hsp; simp only [oT] at this; exact this.symm
          rcases hobs s hmem with h' | h'
          · rw [hBs, h']; exact hA.1.1
          · rw [hBs, h']; exact (effect_compl hA).1.1
        exact softKraus_pair θ B hB _
  · intro q l hql o
    have hb : alg1Bit (flp l o) q = alg1Bit o q := by rw [bit_flip]; simp [show q ≠ l by omega]
    unfold KqP
    rw [← hst, hb]
    by_cases hq0 : q < st.ptr
    · simp only [hq0, if_true]
    · simp only [hq0, if_false]
      rw [roundA_prefix A st hlen o (flp l o) q (by omega) (agree_flip l q (by omega) o)]

end compl

end L12


namespace L12

open L47 L47A L47C L47D

variable {d : ℕ}

/-- **The protocol**: Algorithm 1 as an online protocol with outcome strings `Fin (2(m+K)) → Bool`. -/
noncomputable def proto (n m K : ℕ) (ε lam : ℝ) : OnlineProtocol d n (Fin (2 * (m + K)) → Bool) where
  kraus h A o := by
    classical
    exact if ShadowTomography.UpperBound.IsEffect A then PKg (KqP n K ε lam h A) o (2 * (m + K))
      else (if o = (fun _ => false) then 1 else 0)
  answer h A o := ansA n K ε lam A o (stH n K ε lam h)
  complete := fun h A => by
    classical
    by_cases hA : ShadowTomography.UpperBound.IsEffect A
    · simp only [hA, if_true]; exact kq_complete h A hA
    · simp only [hA, if_false]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp
      · intro o _ ho; simp [ho]
      · intro h'; exact absurd (Finset.mem_univ _) h'

lemma ofFn_fold {σ α : Type} (f : σ → α → σ) (init : σ) {m : ℕ} (o : Fin m → α) (e : ℕ → α)
    (he : ∀ t (h : t < m), e t = o ⟨t, h⟩) :
    (List.ofFn o).foldl f init = (List.range m).foldl (fun s t => f s (e t)) init := by
  have : List.ofFn o = (List.range m).map e := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      rw [he i (by simpa using h1)]
  rw [this, List.foldl_map]

lemma foldl_kraus (ε lam : ℝ) {n : ℕ} (l : List (Alg1Step d)) :
    ∀ a : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
      l.foldl (fun acc s => softKraus n ε lam s.thr s.obs s.flag * acc) a = prodSteps ε lam l * a := by
  induction l with
  | nil => intro a; simp [prodSteps]
  | cons s l ih =>
    intro a
    simp only [List.foldl_cons, prodSteps]
    rw [ih, ih (softKraus n ε lam s.thr s.obs s.flag * 1), Matrix.mul_one, Matrix.mul_assoc]

lemma prodSteps_app (ε lam : ℝ) {n : ℕ} (l₁ l₂ : List (Alg1Step d)) :
    prodSteps (n := n) ε lam (l₁ ++ l₂) = prodSteps ε lam l₂ * prodSteps ε lam l₁ := by
  unfold prodSteps
  rw [List.foldl_append, foldl_kraus]; rfl

section runs
variable (n m K : ℕ) (ε lam : ℝ) (adv : Adversary d)

/-- the state of Algorithm 1 after `t` rounds on `ω` -/
noncomputable def at_ {N : ℕ} (ω : Fin N → Bool) (t : ℕ) : Alg1State d n :=
  (List.range t).foldl (fun st _ => alg1Round n K ε lam adv ω st) st0

/-- mask the bits from position `p` on -/
def mask {N : ℕ} (ω : Fin N → Bool) (p : ℕ) : Fin N → Bool := fun i => if i.val < p then ω i else false

/-- the outcome of round `t` in the protocol run attached to `ω` -/
noncomputable def phiE {N : ℕ} (ω : Fin N → Bool) (t : ℕ) : Fin N → Bool :=
  mask ω (at_ n K ε lam adv ω (t + 1)).ptr

/-- the protocol history after `t` rounds attached to `ω` -/
noncomputable def Hist {N : ℕ} (ω : Fin N → Bool) (t : ℕ) : List (Matrix (Fin d) (Fin d) ℂ × (Fin N → Bool)) :=
  (List.range t).map (fun s => (adv.obs (at_ n K ε lam adv ω s).transcript, phiE n K ε lam adv ω s))

end runs

section runlemmas
variable {n m K : ℕ} {ε lam : ℝ} {adv : Adversary d}

lemma at_succ {N : ℕ} (ω : Fin N → Bool) (t : ℕ) :
    at_ n K ε lam adv ω (t + 1) = alg1Round n K ε lam adv ω (at_ n K ε lam adv ω t) := by
  unfold at_; rw [List.range_succ, List.foldl_append]; rfl

lemma at_transcript_length {N : ℕ} (ω : Fin N → Bool) : ∀ t, (at_ n K ε lam adv ω t).transcript.length = t
  | 0 => rfl
  | t + 1 => by
    rw [at_succ, round_eq_roundA, roundA_transcript, List.length_append, at_transcript_length ω t]; rfl

lemma bit_mask {N : ℕ} (ω : Fin N → Bool) (p i : ℕ) :
    alg1Bit (mask ω p) i = if i < p then alg1Bit ω i else false := by
  unfold alg1Bit mask
  by_cases h : i < N
  · simp only [h, dif_pos]
  · simp [h]

lemma agree_mask {N : ℕ} (ω : Fin N → Bool) (p : ℕ) : AgreeBelow ω (mask ω p) p := by
  intro i hi; rw [bit_mask]; simp [hi]

end runlemmas

end L12


namespace L12

open L47 L47A L47C L47D

variable {d : ℕ}

section corr
variable {n m K : ℕ} {ε lam : ℝ} {adv : Adversary d}

lemma Hist_length {N : ℕ} (ω : Fin N → Bool) (t : ℕ) : (Hist n K ε lam adv ω t).length = t := by
  simp [Hist]

lemma Hist_succ {N : ℕ} (ω : Fin N → Bool) (t : ℕ) :
    Hist n K ε lam adv ω (t + 1) = Hist n K ε lam adv ω t ++
      [(adv.obs (at_ n K ε lam adv ω t).transcript, phiE n K ε lam adv ω t)] := by
  simp [Hist, List.range_succ]

lemma Hist_get {N : ℕ} (ω : Fin N → Bool) (t s : ℕ) (hs : s < t) :
    (Hist n K ε lam adv ω t)[s]? = some (adv.obs (at_ n K ε lam adv ω s).transcript, phiE n K ε lam adv ω s) := by
  simp [Hist, List.getElem?_range hs]

lemma advH_obs {N : ℕ} (ω : Fin N → Bool) (t s : ℕ) (hs : s < t) (T : List (Matrix (Fin d) (Fin d) ℂ × ℝ))
    (hT : T.length = s) :
    (advH (Hist n K ε lam adv ω t)).obs T = adv.obs (at_ n K ε lam adv ω s).transcript := by
  have hg := Hist_get (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω t s hs
  unfold advH
  dsimp only
  rw [hT, hg]
  simp only [Option.map_some, Option.getD_some]
  exact if_pos (adv.isEffect _)

/-- the history adversary reproduces the true adversary along the run -/
lemma fold_advH {N : ℕ} (ω : Fin N → Bool) (t : ℕ) (s : ℕ) (hs : s ≤ t) :
    (List.range s).foldl (fun st _ => alg1Round n K ε lam (advH (Hist n K ε lam adv ω t)) ω st) st0 =
      at_ n K ε lam adv ω s := by
  induction s with
  | zero => simp only [List.range_zero, List.foldl_nil, at_]
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      at_succ, round_eq_roundA, round_eq_roundA,
      advH_obs ω t s (by omega) _ (at_transcript_length ω s)]

theorem stH_Hist {N : ℕ} (ω : Fin N → Bool) (t : ℕ) :
    stH n K ε lam (Hist n K ε lam adv ω t) = at_ n K ε lam adv ω t := by
  rcases t with _ | t
  · simp only [stH, at_, Hist_length, List.range_zero, List.foldl_nil]
  · have hw : wHist (Hist n K ε lam adv ω (t + 1)) = mask ω (at_ n K ε lam adv ω (t + 1)).ptr := by
      unfold wHist; rw [Hist_succ]; simp [phiE]
    unfold stH
    rw [Hist_length, hw]
    have hG := good_run (n := n) (N := N) K ε lam (advH (Hist n K ε lam adv ω (t + 1))) (t + 1)
    have h1 := fold_advH (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω (t + 1) (t + 1) le_rfl
    have := hG.loc ω (mask ω (at_ n K ε lam adv ω (t + 1)).ptr) st0 (at_ n K ε lam adv ω (t + 1)).ptr
      (agree_mask ω _) (by simp only [h1]; exact le_rfl)
    simp only [Prod.mk.injEq, and_true] at this
    rw [this, h1]

/-- the protocol's round on the masked outcome string is the true round -/
theorem round_phi {N : ℕ} (ω : Fin N → Bool) (t : ℕ) :
    roundA n K ε lam (adv.obs (at_ n K ε lam adv ω t).transcript) (phiE n K ε lam adv ω t)
        (at_ n K ε lam adv ω t) = at_ n K ε lam adv ω (t + 1) ∧
    ansA n K ε lam (adv.obs (at_ n K ε lam adv ω t).transcript) (phiE n K ε lam adv ω t)
        (at_ n K ε lam adv ω t) =
      ansA n K ε lam (adv.obs (at_ n K ε lam adv ω t).transcript) ω (at_ n K ε lam adv ω t) := by
  have he : at_ n K ε lam adv ω (t + 1) =
      roundA n K ε lam (adv.obs (at_ n K ε lam adv ω t).transcript) ω (at_ n K ε lam adv ω t) := by
    rw [at_succ, round_eq_roundA]
  have hG := good_roundA (n := n) (K := K) (ε := ε) (lam := lam) (N := N)
    (adv.obs (at_ n K ε lam adv ω t).transcript)
  have := hG.loc ω (phiE n K ε lam adv ω t) (at_ n K ε lam adv ω t)
    (at_ n K ε lam adv ω (t + 1)).ptr (by unfold phiE; exact agree_mask ω _) (by rw [he])
  simp only [Prod.mk.injEq, and_true] at this
  refine ⟨by rw [this, he], ?_⟩
  have h2 := congrArg Alg1State.transcript this
  rw [roundA_transcript, roundA_transcript] at h2
  have := List.append_cancel_left h2
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at this
  exact this

end corr

end L12


namespace L12

open L47 L47A L47C L47D

variable {d : ℕ}

section kr
variable {n m K : ℕ} {ε lam : ℝ} {adv : Adversary d}

lemma wHist_bit {N : ℕ} (ω : Fin N → Bool) (t q : ℕ) (hq : q < (at_ n K ε lam adv ω t).ptr) :
    alg1Bit (wHist (Hist n K ε lam adv ω t)) q = alg1Bit ω q := by
  rcases t with _ | t
  · simp [at_, st0] at hq
  · have hw : wHist (Hist n K ε lam adv ω (t + 1)) = mask ω (at_ n K ε lam adv ω (t + 1)).ptr := by
      unfold wHist; rw [Hist_succ]; simp [phiE]
    rw [hw, bit_mask, if_pos hq]

lemma at_inv1 {N : ℕ} (ω : Fin N → Bool) (t : ℕ) : Inv1 ε lam ω (at_ n K ε lam adv ω t) :=
  (good_run (n := n) (N := N) K ε lam adv t).inv ω st0
    ⟨rfl, fun i hi => by simp [st0] at hi, by simp [st0, prodSteps]⟩

lemma at_app {N : ℕ} (ω : Fin N → Bool) (t : ℕ) : ∃ l, (at_ n K ε lam adv ω (t + 1)).steps =
    (at_ n K ε lam adv ω t).steps ++ l ∧ (at_ n K ε lam adv ω (t + 1)).ptr = (at_ n K ε lam adv ω t).ptr + l.length := by
  rw [at_succ]; exact (good_round (n := n) (N := N) K ε lam adv).app ω _

theorem kraus_phi (ω : Fin (2 * (m + K)) → Bool) (t : ℕ)
    (hptr : (at_ n K ε lam adv ω (t + 1)).ptr ≤ 2 * (m + K)) :
    PKg (KqP n K ε lam (Hist n K ε lam adv ω t) (adv.obs (at_ n K ε lam adv ω t).transcript))
        (phiE n K ε lam adv ω t) (2 * (m + K)) =
      prodSteps ε lam ((at_ n K ε lam adv ω (t + 1)).steps.drop (at_ n K ε lam adv ω t).ptr) := by
  set p₀ := (at_ n K ε lam adv ω t).ptr with hp₀
  set p₁ := (at_ n K ε lam adv ω (t + 1)).ptr with hp₁
  set S := (at_ n K ε lam adv ω (t + 1)).steps with hS
  have hI1 := at_inv1 (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω (t + 1)
  have hlen1 : S.length = p₁ := hI1.len
  obtain ⟨l, hl, hlp⟩ := at_app (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω t
  have hp01 : p₀ ≤ p₁ := by rw [hp₁, hlp]; omega
  have hst := stH_Hist (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω t
  have hR := (round_phi (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω t).1
  have hbit : ∀ q, alg1Bit (phiE n K ε lam adv ω t) q = if q < p₁ then alg1Bit ω q else false := by
    intro q; unfold phiE; rw [bit_mask]
  have key : ∀ j ≤ 2 * (m + K),
      PKg (KqP n K ε lam (Hist n K ε lam adv ω t) (adv.obs (at_ n K ε lam adv ω t).transcript))
        (phiE n K ε lam adv ω t) j = prodSteps ε lam ((S.drop p₀).take (j - p₀)) := by
    intro j
    induction j with
    | zero => intro _; simp [PKg, prodSteps]
    | succ j ih =>
      intro hj
      simp only [PKg]
      rw [ih (by omega)]
      unfold KqP
      rw [hst, hR, ← hp₀]
      by_cases hj0 : j < p₀
      · have hb1 : alg1Bit (phiE n K ε lam adv ω t) j = alg1Bit ω j := by
          rw [hbit, if_pos (show j < p₁ by omega)]
        have hb2 := wHist_bit (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω t j hj0
        rw [if_pos hj0, hb1, hb2, if_pos rfl, Matrix.one_mul, show j + 1 - p₀ = j - p₀ by omega]
      · rw [if_neg hj0]
        by_cases hj1 : j < p₁
        · have hjS : j < S.length := by omega
          rw [← hS, List.getElem?_eq_getElem hjS, Option.map_some]
          simp only [oT]
          rw [hbit, if_pos hj1, ← hI1.flag j hjS, show j + 1 - p₀ = (j - p₀) + 1 by omega,
            List.take_add_one, List.getElem?_drop, show p₀ + (j - p₀) = j by omega,
            List.getElem?_eq_getElem hjS, Option.toList_some, prodSteps_append]
        · have hjS : S.length ≤ j := by omega
          rw [← hS, List.getElem?_eq_none hjS, Option.map_none]
          simp only
          rw [hbit, if_neg hj1]
          simp only [Bool.false_eq_true, if_false, Matrix.one_mul]
          rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
  rw [key _ le_rfl, List.take_of_length_le (by simp; omega)]

end kr

end L12


namespace L12

open L47 L47A L47C L47D

variable {d : ℕ}

section fold
variable {n m K : ℕ} {ε lam : ℝ} {adv : Adversary d}

/-- the step function of `successProb` -/
noncomputable abbrev stepF (P : OnlineProtocol d n (Fin (2 * (m + K)) → Bool)) (adv : Adversary d)
    (st : List (Matrix (Fin d) (Fin d) ℂ × (Fin (2 * (m + K)) → Bool)) × List (Matrix (Fin d) (Fin d) ℂ × ℝ) ×
      Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (ot : Fin (2 * (m + K)) → Bool) :
    List (Matrix (Fin d) (Fin d) ℂ × (Fin (2 * (m + K)) → Bool)) × List (Matrix (Fin d) (Fin d) ℂ × ℝ) ×
      Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  let A := adv.obs st.2.1
  (st.1 ++ [(A, ot)], st.2.1 ++ [(A, P.answer st.1 A ot)], P.kraus st.1 A ot * st.2.2)

theorem fold_phi (ω : Fin (2 * (m + K)) → Bool)
    (hptr : ∀ t ≤ m, (at_ n K ε lam adv ω t).ptr ≤ 2 * (m + K)) :
    ∀ t ≤ m, (List.range t).foldl (fun s t => stepF (proto n m K ε lam) adv s (phiE n K ε lam adv ω t)) ([], [], 1) =
      (Hist n K ε lam adv ω t, (at_ n K ε lam adv ω t).transcript, prodSteps ε lam (at_ n K ε lam adv ω t).steps) := by
  intro t
  induction t with
  | zero => intro _; simp [Hist, at_, st0, prodSteps]
  | succ t ih =>
    intro ht
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    obtain ⟨hR, hans⟩ := round_phi (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω t
    have hst := stH_Hist (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω t
    have hkr := kraus_phi (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω t (hptr (t + 1) ht)
    obtain ⟨l, hl, -⟩ := at_app (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω t
    have hlen := (at_inv1 (n := n) (K := K) (ε := ε) (lam := lam) (adv := adv) ω t).len
    unfold stepF
    simp only [proto]
    rw [if_pos (adv.isEffect _), hkr, hst, hans, Hist_succ]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      rw [at_succ, round_eq_roundA, roundA_transcript]
    · simp only
      rw [hl, ← hlen, List.drop_left, ← prodSteps_app]

/-- outcome probabilities computed with `ρ^{⊗n}` are nonnegative -/
lemma tr_nonneg {n : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    0 ≤ (M * ShadowTomography.UpperBound.tensorPow ρ n * Mᴴ).trace.re := by
  obtain ⟨ψ, hψ, hm⟩ := purif ρ hρ
  have : (M * ShadowTomography.UpperBound.tensorPow ρ n * Mᴴ).trace =
      (lift (r := d) M * Psi ψ n * (lift (r := d) M)ᴴ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm (lift (r := d) M * Psi ψ n),
      ← Matrix.mul_assoc, ← lift_conjTranspose, ← lift_mul, trace_lift_mul, hm]
  rw [this]
  exact trace_psd_nonneg ((Psi_psd ψ).mul_mul_conjTranspose_same _)

/-- the same, for any `Fintype` instance on the index type (instances are subsingletons) -/
lemma tr_nonneg' {n : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    {iF : Fintype (Fin n → Fin d)} (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    0 ≤ (letI := iF; (M * ShadowTomography.UpperBound.tensorPow ρ n * Mᴴ).trace.re) := by
  have : iF = Pi.instFintype := Subsingleton.elim _ _
  subst this
  exact tr_nonneg ρ hρ M

lemma tr_inst_eq {n : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) {iF : Fintype (Fin n → Fin d)}
    (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    (letI := iF; (M * ShadowTomography.UpperBound.tensorPow ρ n * Mᴴ).trace.re) =
      (M * ShadowTomography.UpperBound.tensorPow ρ n * Mᴴ).trace.re := by
  have : iF = Pi.instFintype := Subsingleton.elim _ _
  subst this
  rfl

end fold

end L12


namespace L12

open L47 L47A L47C L47D

variable {d : ℕ}

section succ
variable {n m K : ℕ} {ε lam : ℝ}

lemma sum_ge_of_inj {α β κ : Type} {iα : Fintype α} {iβ : Fintype β} [iS : Fintype κ]
    (f : α → ℝ) (C : β → Prop) (D : ∀ b, Decidable (C b)) (Mb : β → Matrix κ κ ℂ) (T : Matrix κ κ ℂ)
    (S : Finset α) (phi : α → β) (hinj : Set.InjOn phi S) (hT : ∀ M : Matrix κ κ ℂ, 0 ≤ (M * T * Mᴴ).trace.re)
    (hf : ∀ a ∉ S, f a = 0)
    (hfg : ∀ a ∈ S, f a ≤ 0 ∨ (C (phi a) ∧ f a ≤ (Mb (phi a) * T * (Mb (phi a))ᴴ).trace.re))
    {iκ : Fintype κ} :
    ∑ a ∈ @Finset.univ α iα, f a ≤
      ∑ b ∈ @Finset.univ β iβ, @ite ℝ (C b) (D b) (letI := iκ; (Mb b * T * (Mb b)ᴴ).trace.re) 0 := by
  classical
  obtain rfl : iκ = iS := Subsingleton.elim _ _
  have hg : ∀ b, 0 ≤ @ite ℝ (C b) (D b) ((Mb b * T * (Mb b)ᴴ).trace.re) 0 := fun b => by
    by_cases h : C b
    · rw [if_pos h]; exact hT _
    · rw [if_neg h]
  calc ∑ a ∈ @Finset.univ α iα, f a = ∑ a ∈ S, f a :=
        (Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => hf a ha)).symm
    _ ≤ ∑ a ∈ S, @ite ℝ (C (phi a)) (D (phi a)) ((Mb (phi a) * T * (Mb (phi a))ᴴ).trace.re) 0 := by
        refine Finset.sum_le_sum fun a ha => ?_
        rcases hfg a ha with h | ⟨h1, h2⟩
        · exact le_trans h (hg _)
        · rw [if_pos h1]; exact h2
    _ = ∑ b ∈ S.image phi, @ite ℝ (C b) (D b) ((Mb b * T * (Mb b)ᴴ).trace.re) 0 :=
        (Finset.sum_image (f := fun b => @ite ℝ (C b) (D b) ((Mb b * T * (Mb b)ᴴ).trace.re) 0)
          (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ b ∈ @Finset.univ β iβ, @ite ℝ (C b) (D b) ((Mb b * T * (Mb b)ᴴ).trace.re) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hg b)

lemma at_ptr_le (hK : 1 ≤ K) (adv : Adversary d) (ω : Fin (2 * (m + K)) → Bool) :
    ∀ t ≤ m, (at_ n K ε lam adv ω t).ptr ≤ 2 * (m + K) := by
  intro t ht
  obtain ⟨h1, h2⟩ := run_inv2 (n := n) K ε lam m hK adv ω t
  have := h1.le
  unfold at_; omega

lemma run_eq_at (adv : Adversary d) (ω : Fin (2 * (m + K)) → Bool) :
    alg1Run n m K ε lam adv ω = at_ n K ε lam adv ω m := by
  unfold alg1Run at_ st0; rfl

open Classical in
theorem succ_ge (hm : 1 ≤ m) (hK : 1 ≤ K) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (adv : Adversary d)
    (hgood : ∀ ω, ¬ alg1Bad n m K ε lam adv ρ ω → ∀ t < m,
      |alg1Out n m K ε lam adv ω t - (alg1Obs n m K ε lam adv ω t * ρ).trace.re| ≤ ε) :
    (∑ ω : Fin (2 * (m + K)) → Bool, if alg1Bad n m K ε lam adv ρ ω then 0 else alg1Prob n m K ε lam adv ρ ω) ≤
      successProb m (proto n m K ε lam) ρ adv ε := by
  unfold successProb
  let phi : (Fin (2 * (m + K)) → Bool) → (Fin m → (Fin (2 * (m + K)) → Bool)) :=
    fun ω t => phiE n K ε lam adv ω t
  let cS : (Fin (2 * (m + K)) → Bool) → Prop :=
    fun ω => ∀ s : Fin (2 * (m + K)), ¬ ((alg1Run n m K ε lam adv ω).ptr ≤ s.val ∧ ω s = true)
  have hrun : ∀ ω, (List.ofFn (phi ω)).foldl (stepF (proto n m K ε lam) adv) ([], [], 1) =
      (Hist n K ε lam adv ω m, (at_ n K ε lam adv ω m).transcript,
        prodSteps ε lam (at_ n K ε lam adv ω m).steps) := by
    intro ω
    rw [ofFn_fold _ _ _ (phiE n K ε lam adv ω) (fun t h => rfl)]
    exact fold_phi ω (at_ptr_le hK adv ω) m le_rfl
  have hmask : ∀ w : Fin (2 * (m + K)) → Bool, cS w → mask w (at_ n K ε lam adv w m).ptr = w := by
    intro w hw
    funext i
    unfold mask
    split_ifs with hi
    · rfl
    · have := hw i
      rw [run_eq_at] at this
      push Not at hi
      cases hwi : w i
      · rfl
      · exact absurd ⟨hi, hwi⟩ this
  refine sum_ge_of_inj _ _ _ _ _ (Finset.univ.filter cS) phi ?_ ?_ ?_ ?_
  · intro ω hω ω' hω' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hω hω'
    have h1 := congrFun heq ⟨m - 1, by omega⟩
    simp only [phi, phiE, show m - 1 + 1 = m by omega] at h1
    rw [hmask ω hω, hmask ω' hω'] at h1
    exact h1
  · intro M
    exact tr_nonneg ρ hρ M
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    simp only [cS, not_forall, not_not] at hω
    obtain ⟨s, hs⟩ := hω
    have : alg1Kraus n m K ε lam adv ω = 0 := by
      unfold alg1Kraus
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), zero_smul]
    split_ifs
    · rfl
    · unfold alg1Prob; rw [this]; simp
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    by_cases hb : alg1Bad n m K ε lam adv ρ ω
    · left; rw [if_pos hb]
    · right
      rw [if_neg hb]
      have hr := hrun ω
      beta_reduce
      rw [hr]
      have hkr : alg1Kraus n m K ε lam adv ω = prodSteps ε lam (at_ n K ε lam adv ω m).steps := by
        unfold alg1Kraus
        rw [Finset.prod_eq_one (fun s _ => by simp only [cS] at hω; simp [hω s]), one_smul,
          (run_inv1 (n := n) m K ε lam adv ω).kraus, run_eq_at]
      refine ⟨?_, by unfold alg1Prob; rw [hkr]⟩
      intro p hp
      obtain ⟨t, ht, htp⟩ := List.mem_iff_getElem.mp hp
      have htm : t < m := by rw [at_transcript_length] at ht; exact ht
      have := hgood ω hb t htm
      unfold alg1Out alg1Obs at this
      rw [run_eq_at, List.getD_eq_getElem _ _ ht, htp] at this
      exact this

end succ

end L12


namespace L12

open L47 L47A L47C L47D

variable {d : ℕ}

section total
variable {n m K : ℕ} {ε lam : ℝ}

/-- Algorithm 1's outcome probabilities sum to one -/
theorem total_prob (hε : 0 < ε) (hK : 1 ≤ K) (hlam : 0 < lam) (hlamn : lam ≤ n)
    (hnε : 4608 < (n : ℝ) * ε ^ 2) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (adv : Adversary d) :
    ∑ ω : Fin (2 * (m + K)) → Bool, alg1Prob n m K ε lam adv ρ ω = 1 := by
  obtain ⟨ψ, hψ, hm⟩ := purif ρ hρ
  have hcompl : ∀ j < 2 * (m + K), ∀ ω : Fin (2 * (m + K)) → Bool,
      Tj n m K ε lam adv ψ (j + 1) ω + Tj n m K ε lam adv ψ (j + 1) (flp j ω) = Tj n m K ε lam adv ψ j ω := by
    intro j hj ω
    have hbf : alg1Bit (flp j ω) j = !alg1Bit ω j := by rw [bit_flip]; simp [hj]
    have hag : AgreeBelow ω (flp j ω) j := agree_flip j j le_rfl ω
    rcases hb : alg1Bit ω j
    · exact compl_aux hε hK hlam hlamn hnε hψ j ω (flp j ω) hag hb (by rw [hbf, hb]; rfl)
    · have := compl_aux (adv := adv) hε hK hlam hlamn hnε hψ j (flp j ω) ω hag.symm (by rw [hbf, hb]; rfl) hb
      have h2 : Tj n m K ε lam adv ψ j (flp j ω) = Tj n m K ε lam adv ψ j ω := by
        unfold Tj; rw [sig_agree ψ hag]
      linarith
  have hmg := marg (Tj n m K ε lam adv ψ) hcompl (fun _ => 1) 0 (fun _ _ _ => rfl) (2 * (m + K)) (by omega)
  simp only [one_mul, Nat.zero_add] at hmg
  rw [Finset.sum_congr rfl (fun ω _ => prob_eq ω hK ρ ψ hm)]
  change ∑ ω, Tj n m K ε lam adv ψ (2 * (m + K)) ω = 1
  rw [hmg]
  simp only [Tj, sig_zero, Psi_trace ψ hψ, Complex.one_re, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  rw [← mul_pow]; norm_num

end total

/-! ### a protocol that uses no copies -/

/-- the step function of `successProb`, for any outcome type -/
noncomputable abbrev stepF' {n : ℕ} {O : Type} [Fintype O] (P : OnlineProtocol d n O) (adv : Adversary d)
    (st : List (Matrix (Fin d) (Fin d) ℂ × O) × List (Matrix (Fin d) (Fin d) ℂ × ℝ) ×
      Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (ot : O) :
    List (Matrix (Fin d) (Fin d) ℂ × O) × List (Matrix (Fin d) (Fin d) ℂ × ℝ) ×
      Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  let A := adv.obs st.2.1
  (st.1 ++ [(A, ot)], st.2.1 ++ [(A, P.answer st.1 A ot)], P.kraus st.1 A ot * st.2.2)

/-- the protocol with `n = 0` copies that answers `g A` -/
noncomputable def trivProto (g : Matrix (Fin d) (Fin d) ℂ → ℝ) : OnlineProtocol d 0 Unit where
  kraus _ _ _ := 1
  answer _ A _ := g A
  complete := fun _ _ => by simp

lemma trivProto_inv (g : Matrix (Fin d) (Fin d) ℂ → ℝ) (adv : Adversary d) (l : List Unit) :
    ∀ st : List (Matrix (Fin d) (Fin d) ℂ × Unit) × List (Matrix (Fin d) (Fin d) ℂ × ℝ) ×
        Matrix (Fin 0 → Fin d) (Fin 0 → Fin d) ℂ,
      (∀ p ∈ st.2.1, p.2 = g p.1 ∧ ShadowTomography.UpperBound.IsEffect p.1) → st.2.2 = 1 →
      (∀ p ∈ (l.foldl (stepF' (trivProto g) adv) st).2.1, p.2 = g p.1 ∧
          ShadowTomography.UpperBound.IsEffect p.1) ∧ (l.foldl (stepF' (trivProto g) adv) st).2.2 = 1 := by
  induction l with
  | nil => intro st h1 h2; exact ⟨h1, h2⟩
  | cons u l ih =>
    intro st h1 h2
    apply ih
    · intro p hp
      simp only [stepF', List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | hp
      · exact h1 p hp
      · subst hp; exact ⟨rfl, adv.isEffect _⟩
    · simp only [stepF', trivProto, h2, Matrix.one_mul]

end L12


namespace L12

open L47 L47A L47C L47D

variable {d : ℕ}

lemma tensorPow_zero_trace (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ((1 : Matrix (Fin 0 → Fin d) (Fin 0 → Fin d) ℂ) * ShadowTomography.UpperBound.tensorPow ρ 0 *
      (1 : Matrix (Fin 0 → Fin d) (Fin 0 → Fin d) ℂ)ᴴ).trace.re = 1 := by
  simp [Matrix.trace, ShadowTomography.UpperBound.tensorPow]

theorem triv_success (m : ℕ) (ε : ℝ) (g : Matrix (Fin d) (Fin d) ℂ → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (adv : Adversary d)
    (hg : ∀ A, ShadowTomography.UpperBound.IsEffect A → |g A - (A * ρ).trace.re| ≤ ε) :
    9 / 10 ≤ successProb m (trivProto g) ρ adv ε := by
  refine le_trans (show (9 / 10 : ℝ) ≤ ∑ a ∈ (Finset.univ : Finset Unit), (1 : ℝ) by simp; norm_num) ?_
  unfold successProb
  refine sum_ge_of_inj _ _ _ _ _ Finset.univ (fun _ => fun _ => ()) (fun _ _ _ _ _ => rfl) ?_ ?_ ?_
  · intro M; exact tr_nonneg ρ hρ M
  · intro a ha; exact absurd (Finset.mem_univ a) ha
  · intro a _
    right
    obtain ⟨h1, h2⟩ := trivProto_inv g adv (List.ofFn (fun _ : Fin m => ())) ([], [], 1)
      (by simp) rfl
    show (∀ p ∈ ((List.ofFn (fun _ : Fin m => ())).foldl (stepF' (trivProto g) adv) ([], [], 1)).2.1,
        |p.2 - (p.1 * ρ).trace.re| ≤ ε) ∧
      (1 : ℝ) ≤ (((List.ofFn (fun _ : Fin m => ())).foldl (stepF' (trivProto g) adv) ([], [], 1)).2.2 *
        ShadowTomography.UpperBound.tensorPow ρ 0 *
        (((List.ofFn (fun _ : Fin m => ())).foldl (stepF' (trivProto g) adv) ([], [], 1)).2.2)ᴴ).trace.re
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := h1 p hp
      rw [e1]; exact hg p.1 e2
    · rw [h2, tensorPow_zero_trace]

end L12


namespace L12

open L47 L47A L47C L47D

/-- parameter arithmetic for the main case -/
theorem params (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (Kp : ℝ) (hKp : 2 ≤ Kp) :
    let Kn : ℕ := ⌈Kp⌉₊
    let L : ℝ := Real.log (80 * (m + Kn))
    let n : ℕ := ⌈6880 * Real.sqrt Kn * L / ε ^ 2⌉₊
    let lam : ℝ := ε * n / (430 * Real.sqrt Kn)
    1 ≤ Kn ∧ Kp ≤ Kn ∧ 0 < lam ∧ lam ≤ n ∧ 4608 < (n : ℝ) * ε ^ 2 ∧
    9216 * lam ^ 2 * Kn / ((n : ℝ) ^ 2 * ε ^ 2) + 4 * (m + Kn) * Real.exp (-(lam * ε / 16)) ≤ 1 / 10 ∧
    (n : ℝ) ≤ 10 ^ 7 * Real.sqrt Kp * Real.log (m + Kp) / ε ^ 2 := by
  intro Kn L n lam
  have hKn1 : Kp ≤ Kn := Nat.le_ceil Kp
  have hKn2 : (Kn : ℝ) < Kp + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKn : 1 ≤ Kn := by exact_mod_cast (show (1 : ℝ) ≤ Kn by linarith)
  have hKnR : (1 : ℝ) ≤ Kn := by exact_mod_cast hKn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsKn : 1 ≤ Real.sqrt Kn := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hKnR
  have hε2' : ε ^ 2 < 1 / 4 := by nlinarith
  have he2 : 0 < ε ^ 2 := by positivity
  have hL1 : 1 ≤ L := by
    have h80 : Real.exp 1 ≤ 80 * (m + Kn) := by
      have := Real.exp_one_lt_d9; nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) h80
  have hn0 : 6880 * Real.sqrt Kn * L / ε ^ 2 ≤ n := Nat.le_ceil _
  have hn1 : (n : ℝ) < 6880 * Real.sqrt Kn * L / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn0
  have hnε : 4608 < (n : ℝ) * ε ^ 2 := by
    have : 6880 * Real.sqrt Kn * L ≤ (n : ℝ) * ε ^ 2 := by
      rw [div_le_iff₀ he2] at hn0; exact hn0
    nlinarith
  refine ⟨hKn, hKn1, by positivity, ?_, hnε, ?_, ?_⟩
  · -- lam ≤ n
    show ε * n / (430 * Real.sqrt Kn) ≤ n
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · -- the bad probability is at most 1/10
    have h1 : 9216 * lam ^ 2 * Kn / ((n : ℝ) ^ 2 * ε ^ 2) = 9216 / 184900 := by
      show 9216 * (ε * n / (430 * Real.sqrt Kn)) ^ 2 * Kn / ((n : ℝ) ^ 2 * ε ^ 2) = 9216 / 184900
      have hs : Real.sqrt (Kn : ℝ) ^ 2 = Kn := Real.sq_sqrt (by linarith)
      field_simp
      rw [hs]; ring
    have h2 : L ≤ lam * ε / 16 := by
      show L ≤ ε * n / (430 * Real.sqrt Kn) * ε / 16
      have : 6880 * Real.sqrt Kn * L ≤ (n : ℝ) * ε ^ 2 := by
        rw [div_le_iff₀ he2] at hn0; exact hn0
      rw [show ε * n / (430 * Real.sqrt Kn) * ε / 16 = (n * ε ^ 2) / (6880 * Real.sqrt Kn) by
        field_simp; ring]
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : Real.exp (-(lam * ε / 16)) ≤ 1 / (80 * (m + Kn)) := by
      calc Real.exp (-(lam * ε / 16)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (80 * (m + Kn)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    have h4 : 4 * (m + Kn) * Real.exp (-(lam * ε / 16)) ≤ 1 / 20 := by
      calc 4 * (m + Kn) * Real.exp (-(lam * ε / 16)) ≤ 4 * (m + Kn) * (1 / (80 * (m + Kn))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 1 / 20 := by field_simp; ring
    rw [h1]; linarith
  · -- the number of copies
    have hlog2 := Real.log_two_gt_d9
    have hmK : (2 : ℝ) ≤ m + Kp := by linarith
    have hlgK : 0.69 ≤ Real.log (m + Kp) := by
      have := Real.log_le_log (by norm_num) hmK; linarith
    have hsK : 1 ≤ Real.sqrt Kp := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hsKn2 : Real.sqrt Kn ≤ 2 * Real.sqrt Kp := by
      have : Real.sqrt (Kn : ℝ) ≤ Real.sqrt (4 * Kp) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at this
      exact this
    have hL2 : L ≤ 232 * Real.log (m + Kp) := by
      have h160 : Real.log 160 ≤ 159 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 160 by norm_num); linarith
      have : L ≤ Real.log 160 + Real.log (m + Kp) := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by positivity) (by nlinarith)
      nlinarith
    have hX : 1 ≤ Real.sqrt Kp * Real.log (m + Kp) / ε ^ 2 := by
      rw [le_div_iff₀ he2]; nlinarith
    have hA : 6880 * Real.sqrt Kn * L / ε ^ 2 ≤ 3192320 * (Real.sqrt Kp * Real.log (m + Kp) / ε ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right he2]
      have hL0 : 0 ≤ L := by linarith
      calc 6880 * Real.sqrt Kn * L ≤ 6880 * (2 * Real.sqrt Kp) * (232 * Real.log (m + Kp)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hsKn2 (by norm_num)) hL2 hL0 (by positivity)
        _ = 3192320 * (Real.sqrt Kp * Real.log (m + Kp)) := by ring
    have : 10 ^ 7 * Real.sqrt Kp * Real.log (m + Kp) / ε ^ 2 =
        10 ^ 7 * (Real.sqrt Kp * Real.log (m + Kp) / ε ^ 2) := by ring
    rw [this]; linarith

end L12


open scoped ComplexOrder
open OnlineShadow.LogRate

theorem solution :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (d m : ℕ) (ε : ℝ), 1 ≤ m → 0 < ε →
        let K : ℝ := C₁ * Real.log d / ε ^ 2
        ∃ n : ℕ, (n : ℝ) ≤ C₂ * Real.sqrt K * Real.log (m + K) / ε ^ 2 ∧
          ∃ (O : Type) (_ : Fintype O) (P : OnlineProtocol d n O),
            ∀ ρ : Matrix (Fin d) (Fin d) ℂ, WildeQIT.IsDensityOperator ρ →
              ∀ adv : Adversary d, 9 / 10 ≤ successProb m P ρ adv ε := by
  obtain ⟨C₀, hC₀, h44⟩ := OnlineShadow.LogRate.lemma_4_4
  refine ⟨max C₀ 1, 10 ^ 7, by positivity, by norm_num, ?_⟩
  intro d m ε hm hε K
  have hlogd : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hK0 : 0 ≤ K := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hzero : ((0 : ℕ) : ℝ) ≤ 10 ^ 7 * Real.sqrt K * Real.log (m + K) / ε ^ 2 := by
    have : 0 ≤ Real.log (m + K) := Real.log_nonneg (by linarith)
    simp only [Nat.cast_zero]; positivity
  by_cases hd : d ≤ 1
  · refine ⟨0, hzero, Unit, inferInstance, L12.trivProto (fun A => A.trace.re), ?_⟩
    intro ρ hρ adv
    refine L12.triv_success m ε _ ρ hρ adv ?_
    intro A _
    interval_cases d
    · exfalso; have := hρ.2; simp [Matrix.trace] at this
    · have h1 : ρ 0 0 = 1 := by have := hρ.2; simpa [Matrix.trace] using this
      have : (A * ρ).trace = A.trace := by
        simp [Matrix.trace, Matrix.mul_apply, h1]
      rw [this, sub_self, abs_zero]; exact hε.le
  by_cases hε2 : 1 / 2 ≤ ε
  · refine ⟨0, hzero, Unit, inferInstance, L12.trivProto (fun _ => 1 / 2), ?_⟩
    intro ρ hρ adv
    refine L12.triv_success m ε _ ρ hρ adv ?_
    intro A hA
    have h0 : 0 ≤ (A * ρ).trace.re := L47A.trace_mul_psd hA.1 hρ.1
    have h1 : 0 ≤ ((1 - A) * ρ).trace.re := L47A.trace_mul_psd hA.2 hρ.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.2, Complex.one_re] at h1
    rw [abs_le]; constructor <;> linarith
  push Not at hd hε2
  have hKp : 2 ≤ K := by
    have hlog2 := Real.log_two_gt_d9
    have hl : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) (by exact_mod_cast hd)
    have he2 : ε ^ 2 < 1 / 4 := by nlinarith
    have he2' : 0 < ε ^ 2 := by positivity
    show 2 ≤ max C₀ 1 * Real.log d / ε ^ 2
    rw [le_div_iff₀ he2']
    have : 1 ≤ max C₀ 1 := le_max_right _ _
    nlinarith
  obtain ⟨hKn, hKn1, hlam, hlamn, hnε, hbad, hnb⟩ := L12.params m hm ε hε hε2 K hKp
  set n : ℕ := ⌈6880 * Real.sqrt (⌈K⌉₊ : ℝ) * Real.log (80 * (m + (⌈K⌉₊ : ℝ))) / ε ^ 2⌉₊ with hn
  set lam : ℝ := ε * n / (430 * Real.sqrt (⌈K⌉₊ : ℝ)) with hlamdef
  refine ⟨n, hnb, Fin (2 * (m + ⌈K⌉₊)) → Bool, inferInstance, L12.proto n m ⌈K⌉₊ ε lam, ?_⟩
  intro ρ hρ adv
  have hC : C₀ * Real.log d / ε ^ 2 ≤ (⌈K⌉₊ : ℝ) := by
    refine le_trans ?_ hKn1
    show C₀ * Real.log d / ε ^ 2 ≤ max C₀ 1 * Real.log d / ε ^ 2
    gcongr; exact le_max_left _ _
  have hgood := fun ω hω t ht => (h44 d n m ⌈K⌉₊ ε lam hε hKn hC ρ hρ adv ω hω t ht).le
  have hsucc := L12.succ_ge hm hKn ρ hρ adv hgood
  have h47 := L47D.lemma47 n m ⌈K⌉₊ ε lam hε hKn hlam hlamn hnε ρ hρ adv
  have htot := L12.total_prob (m := m) hε hKn hlam hlamn hnε ρ hρ adv
  classical
  have hsplit : ∀ ω : Fin (2 * (m + ⌈K⌉₊)) → Bool,
      (if alg1Bad n m ⌈K⌉₊ ε lam adv ρ ω then 0 else alg1Prob n m ⌈K⌉₊ ε lam adv ρ ω) =
        alg1Prob n m ⌈K⌉₊ ε lam adv ρ ω - (if alg1Bad n m ⌈K⌉₊ ε lam adv ρ ω then alg1Prob n m ⌈K⌉₊ ε lam adv ρ ω else 0) := by
    intro ω; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun ω _ => hsplit ω), Finset.sum_sub_distrib, htot] at hsucc
  linarith
