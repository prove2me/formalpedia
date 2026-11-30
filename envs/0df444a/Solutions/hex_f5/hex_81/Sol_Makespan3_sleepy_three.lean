-- Prove2me | solution 1 for Makespan3.sleepy_three
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-29T18:17:42.401593+00:00
-- url     : https://prove2.me/submissions/3b2b2e30-ec5c-43f9-b686-156c09ca4ba2

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_4a.hex_8a.Thm_Makespan3_runs_exist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Makespan3

namespace Makespan3.AdaptivePrefix

theorem exec_cons {n : ℕ} {r : LockRule} {I : Instance n} {s : State n}
    {es : List (Event n)} (h : Execution r I s es) (hp : s.pending ≠ []) :
    ∃ e es', es = e :: es' ∧ LegalChoice I s e ∧ Execution r I (afterDispatch r I s e) es' := by
  cases h with
  | done hd => exact absurd hd hp
  | step c rest => exact ⟨_, _, rfl, c, rest⟩

/-- `i` unit-free tiny jobs of size `δ` at time `0`, followed by `g` gadget jobs. -/
def pinst (i g : ℕ) (δ : ℝ) (r z : ℕ → ℝ) : Instance (i + g) where
  release j := if j.val < i then 0 else r (j.val - i)
  size j := if j.val < i then δ else z (j.val - i)

/-- Invariant after `k` prefix dispatches. -/
def Inv {n : ℕ} (i : ℕ) (δ : ℝ) (k : ℕ) (s : State n) : Prop :=
  s.count = k ∧ (∀ m, s.ready m ≤ k * δ) ∧ s.lockEnd ≤ k * δ ∧ s.pending.Nodup ∧
    (∀ j : Fin n, i ≤ j.val → j ∈ s.pending) ∧
    s.pending.countP (fun j => decide (j.val < i)) = i - k

theorem countP_prefix (i g : ℕ) :
    (List.finRange (i + g)).countP (fun j => decide (j.val < i)) = i := by
  have h1 : (List.finRange (i + g)).countP (fun j => decide (j.val < i)) =
      ((List.finRange (i + g)).map (fun j : Fin (i + g) => (j : ℕ))).countP
        (fun x => decide (x < i)) := by
    rw [List.countP_map]; rfl
  rw [h1, List.map_coe_finRange_eq_range, List.range_add, List.countP_append]
  have h2 : (List.range i).countP (fun x => decide (x < i)) = i := by
    rw [List.countP_eq_length.2 (by intro a ha; simpa using ha)]; simp
  have h3 : ((List.range g).map (i + ·)).countP (fun x => decide (x < i)) = 0 := by
    rw [List.countP_eq_zero]; intro a ha; simp at ha ⊢; omega
  rw [h2, h3]; rfl

theorem countP_erase_succ {α : Type*} [DecidableEq α] {l : List α} {a : α} {p : α → Bool}
    (ha : a ∈ l) (hp : p a = true) : (l.erase a).countP p + 1 = l.countP p := by
  rw [(List.perm_cons_erase ha).countP_eq p, List.countP_cons, if_pos hp]

theorem inv_initial (i g : ℕ) (δ : ℝ) : Inv i δ 0 (initial (i + g)) :=
  ⟨rfl, fun _ => by simp [initial], by simp [initial], List.nodup_finRange _,
    fun j _ => List.mem_finRange j, by rw [Nat.sub_zero]; exact countP_prefix i g⟩


/-- The prefix phase: from `Inv k`, the first `i - k` dispatches are tiny jobs before `T0`,
and they lead to a state satisfying `Inv i`. -/
theorem prefix_phase {i g : ℕ} {δ T0 : ℝ} {r : LockRule} {I : Instance (i + g)}
    (hδ : 0 < δ) (hT0 : i * δ ≤ T0)
    (hpre : ∀ j : Fin (i + g), j.val < i → I.release j = 0 ∧ I.size j = δ)
    (hpost : ∀ j : Fin (i + g), i ≤ j.val → T0 ≤ I.release j)
    (hr : ∀ k h t j, I.size j = δ → 0 ≤ r (i + g) I k h t j ∧ r (i + g) I k h t j ≤ 1) :
    ∀ d k (s : State (i + g)) es, k + d = i → Inv i δ k s → Execution r I s es →
      ∃ pre post s', es = pre ++ post ∧ (∀ e ∈ pre, e.time < T0) ∧
        Execution r I s' post ∧ Inv i δ i s' := by
  intro d
  induction d with
  | zero =>
    intro k s es hk hinv hex
    simp at hk; subst hk
    exact ⟨[], es, s, rfl, by simp, hex, hinv⟩
  | succ d ih =>
    intro k s es hk hinv hex
    obtain ⟨hc, hready, hlock, hnd, hgad, hcnt⟩ := hinv
    have hpos : 0 < s.pending.countP (fun j => decide (j.val < i)) := by rw [hcnt]; omega
    obtain ⟨j0, hj0, hj0i⟩ := List.countP_pos_iff.1 hpos
    simp only [decide_eq_true_eq] at hj0i
    have hne : s.pending ≠ [] := List.ne_nil_of_mem hj0
    obtain ⟨e, es', rfl, c, rest⟩ := exec_cons hex hne
    have hkδ : (k : ℝ) * δ + δ ≤ T0 := by
      have : ((k : ℝ) + 1) ≤ i := by exact_mod_cast (show k + 1 ≤ i by omega)
      nlinarith
    have ht : e.time ≤ k * δ := by
      have := c.earliest j0 hj0 0
      rw [(hpre j0 hj0i).1] at this
      refine this.trans (max_le ?_ (max_le (hready 0) hlock))
      positivity
    have hjob : e.job.val < i := by
      by_contra hcon; push Not at hcon
      have := hpost e.job hcon
      linarith [c.released]
    have hsz : I.size e.job = δ := (hpre e.job hjob).2
    have hinv' : Inv i δ (k + 1) (afterDispatch r I s e) := by
      refine ⟨by show s.count + 1 = k + 1; rw [hc], ?_, ?_, hnd.erase _, ?_, ?_⟩
      · intro m
        show (if m = e.machine then finish I e else s.ready m) ≤ ((k + 1 : ℕ) : ℝ) * δ
        push_cast
        split_ifs
        · unfold finish; rw [hsz]; linarith
        · linarith [hready m]
      · show e.time + r (i + g) I s.count (component s e.time) e.time e.job * I.size e.job ≤
          ((k + 1 : ℕ) : ℝ) * δ
        push_cast
        rw [hsz]
        have := (hr s.count (component s e.time) e.time e.job hsz).2
        nlinarith
      · intro j hj
        show j ∈ s.pending.erase e.job
        rw [hnd.mem_erase_iff]
        exact ⟨fun h => by subst h; omega, hgad j hj⟩
      · show (s.pending.erase e.job).countP (fun j => decide (j.val < i)) = i - (k + 1)
        have := countP_erase_succ c.pending (p := fun j => decide (j.val < i))
          (by simpa using hjob)
        omega
    obtain ⟨pre, post, s', hes, hpre', hpost', hinv''⟩ := ih (k + 1) _ es' (by omega) hinv' rest
    refine ⟨e :: pre, post, s', by rw [hes]; rfl, ?_, hpost', hinv''⟩
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · linarith
    · exact hpre' e' he'


theorem inv_pending {n i : ℕ} {δ : ℝ} {s : State n} (h : Inv i δ i s) (j : Fin n) :
    j ∈ s.pending ↔ i ≤ j.val := by
  obtain ⟨-, -, -, -, hgad, hcnt⟩ := h
  rw [Nat.sub_self, List.countP_eq_zero] at hcnt
  constructor
  · intro hj; have := hcnt j hj; simp at this; omega
  · exact hgad j

/-- Offline: tiny jobs back to back on machine `0`, then any gadget schedule after `T0`. -/
theorem offline_prefix {i g : ℕ} {δ T : ℝ} {r z : ℕ → ℝ} (hδ : 0 < δ)
    (gs : ℕ → ℝ) (gm : ℕ → Machine)
    (hrel : ∀ q, q < g → r q ≤ gs q)
    (hdis : ∀ q q', q < g → q' < g → q ≠ q' → gm q = gm q' →
      gs q + z q ≤ gs q' ∨ gs q' + z q' ≤ gs q)
    (h0 : ∀ q, q < g → gm q = 0 → i * δ ≤ gs q)
    (hfin : ∀ q, q < g → gs q + z q ≤ T) (hT : i * δ ≤ T) :
    OfflineBy (pinst i g δ r z) T := by
  refine ⟨⟨fun j => if j.val < i then j.val * δ else gs (j.val - i),
    fun j => if j.val < i then 0 else gm (j.val - i)⟩, ⟨?_, ?_⟩, ?_⟩
  · intro j
    simp only [pinst]
    split_ifs with h
    · positivity
    · exact hrel _ (by omega)
  · intro a b hab hm
    simp only [pinst] at hm ⊢
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    by_cases ha : a.val < i <;> by_cases hb : b.val < i <;> simp only [ha, hb, if_true,
      if_false] at hm ⊢
    · rcases Nat.lt_or_gt_of_ne hab' with h | h
      · left
        have : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast h
        nlinarith
      · right
        have : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast h
        nlinarith
    · left
      have := h0 _ (by omega) hm.symm
      have : (a.val : ℝ) + 1 ≤ i := by exact_mod_cast ha
      nlinarith
    · right
      have := h0 _ (by omega) hm
      have : (b.val : ℝ) + 1 ≤ i := by exact_mod_cast hb
      nlinarith
    · exact hdis _ _ (by omega) (by omega) (by omega) hm
  · intro j
    simp only [pinst]
    split_ifs with h
    · have : (j.val : ℝ) + 1 ≤ i := by exact_mod_cast h
      nlinarith
    · exact hfin _ (by omega)

/-- Letting the prefix time shrink to zero. -/
theorem limit_T0 {A ρ P : ℝ} (h : ∀ η > 0, ∃ T0, 0 ≤ T0 ∧ T0 ≤ η ∧ A + T0 ≤ ρ * (T0 + P)) :
    A ≤ ρ * P := by
  by_contra hc
  push Not at hc
  obtain ⟨T0, h0, h1, h2⟩ := h ((A - ρ * P) / (|ρ| + 2)) (by
    apply div_pos <;> linarith [abs_nonneg ρ])
  have hk : (|ρ| + 2) * T0 ≤ A - ρ * P := by
    rw [le_div_iff₀ (by linarith [abs_nonneg ρ])] at h1; linarith
  rcases h0.lt_or_eq with hpos | hz
  · have : (ρ - 1) * T0 < (|ρ| + 2) * T0 :=
      mul_lt_mul_of_pos_right (by linarith [le_abs_self ρ]) hpos
    nlinarith
  · subst hz; nlinarith

theorem avoid2 {i g : ℕ} (hg : 3 ≤ g) (a b : Fin (i + g)) :
    ∃ j : Fin (i + g), i ≤ j.val ∧ j ≠ a ∧ j ≠ b := by
  by_contra hc
  push Not at hc
  have h0 := hc ⟨i, by omega⟩ (by simp)
  have h1 := hc ⟨i + 1, by omega⟩ (by simp)
  have h2 := hc ⟨i + 2, by omega⟩ (by simp)
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

theorem erase_mem {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) {a b : Fin n} (hb : b ∈ l)
    (hab : b ≠ a) : b ∈ l.erase a := (hl.mem_erase_iff).2 ⟨hab, hb⟩

theorem adaptive_lock {n : ℕ} (β : ℕ → ℝ → ℝ) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch (adaptive β) I s e).lockEnd = e.time + β s.count (I.size e.job) * I.size e.job :=
  rfl

theorem adaptive_count {n : ℕ} (β : ℕ → ℝ → ℝ) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch (adaptive β) I s e).count = s.count + 1 := rfl

theorem adaptive_pending {n : ℕ} (β : ℕ → ℝ → ℝ) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch (adaptive β) I s e).pending = s.pending.erase e.job := rfl

/-- Setting up an instance with `i` tiny jobs: validity of the prefix hypotheses. -/
theorem pinst_pre {i g : ℕ} {δ : ℝ} {r z : ℕ → ℝ} (j : Fin (i + g)) (h : j.val < i) :
    (pinst i g δ r z).release j = 0 ∧ (pinst i g δ r z).size j = δ := by
  simp [pinst, h]

theorem pinst_rel {i g : ℕ} {δ : ℝ} {r z : ℕ → ℝ} (j : Fin (i + g)) (h : i ≤ j.val) :
    (pinst i g δ r z).release j = r (j.val - i) := by
  simp [pinst, show ¬ j.val < i by omega]

theorem pinst_size {i g : ℕ} {δ : ℝ} {r z : ℕ → ℝ} (j : Fin (i + g)) (h : i ≤ j.val) :
    (pinst i g δ r z).size j = z (j.val - i) := by
  simp [pinst, show ¬ j.val < i by omega]


theorem three_chain (β : ℕ → ℝ → ℝ) (hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1)
    (i : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (P : ℝ) (hP : 0 < P) (es : List (Event (i + 3)))
    (hes : Runs (adaptive β) (pinst i 3 δ (fun _ => i * δ) (fun _ => P)) es) :
    ∃ e ∈ es, i * δ + P + β i P * P + β (i + 1) P * P ≤
      finish (pinst i 3 δ (fun _ => i * δ) (fun _ => P)) e := by
  let I := pinst i 3 δ (fun _ => i * δ) (fun _ => P)
  have hr : ∀ k h t j, I.size j = δ →
      0 ≤ adaptive β (i + 3) I k h t j ∧ adaptive β (i + 3) I k h t j ≤ 1 := by
    intro k h t j hj
    show 0 ≤ β k (I.size j) ∧ β k (I.size j) ≤ 1
    rw [hj]; exact hβ k δ hδ0
  obtain ⟨pre, post, s, hsplit, -, hpost, hinv⟩ :=
    prefix_phase hδ0 le_rfl (fun j h => pinst_pre j h)
      (fun j h => by rw [pinst_rel j h]) hr i 0 _ es (by omega) (inv_initial i 3 δ) hes
  have hpend := inv_pending hinv
  have hnd := hinv.2.2.2.1
  have hcnt : s.count = i := hinv.1
  obtain ⟨e1, es1, rfl, c1, rest1⟩ := exec_cons hpost
    (List.ne_nil_of_mem ((hpend ⟨i, by omega⟩).2 le_rfl))
  have g1 := (hpend e1.job).1 c1.pending
  have t1 : (i : ℝ) * δ ≤ e1.time := by
    have := c1.released; rw [pinst_rel _ g1] at this; exact this
  have z1 : I.size e1.job = P := pinst_size _ g1
  obtain ⟨j2, hj2, hj2a, -⟩ := avoid2 (le_refl 3) e1.job e1.job
  obtain ⟨e2, es2, rfl, c2, rest2⟩ := exec_cons rest1
    (List.ne_nil_of_mem (erase_mem hnd ((hpend j2).2 hj2) hj2a))
  have g2 := (hpend e2.job).1 (List.mem_of_mem_erase c2.pending)
  have z2 : I.size e2.job = P := pinst_size _ g2
  have t2 : e1.time + β i P * P ≤ e2.time := by
    have := c2.lockExpired; rw [adaptive_lock, hcnt, z1] at this; exact this
  obtain ⟨j3, hj3, hj3a, hj3b⟩ := avoid2 (le_refl 3) e1.job e2.job
  have hm3 : j3 ∈ (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2).pending :=
    erase_mem (hnd.erase _) (erase_mem hnd ((hpend j3).2 hj3) hj3a) hj3b
  obtain ⟨e3, es3, rfl, c3, -⟩ := exec_cons rest2 (List.ne_nil_of_mem hm3)
  have g3 := (hpend e3.job).1 (List.mem_of_mem_erase (List.mem_of_mem_erase c3.pending))
  have z3 : I.size e3.job = P := pinst_size _ g3
  have t3 : e2.time + β (i + 1) P * P ≤ e3.time := by
    have := c3.lockExpired
    rw [adaptive_lock, adaptive_count, hcnt, z2] at this; exact this
  refine ⟨e3, by rw [hsplit]; simp, ?_⟩
  show _ ≤ e3.time + I.size e3.job
  rw [z3]; linarith

end Makespan3.AdaptivePrefix

open Makespan3.AdaptivePrefix in
theorem solution (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ForcedLower (sleepy α) (1 + 2*α) := by
  intro ρ hρ
  let β : ℕ → ℝ → ℝ := fun _ _ => α
  have hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1 := fun _ _ _ => ⟨h0, h1⟩
  let I := pinst 0 3 1 (fun _ => ((0 : ℕ) : ℝ) * 1) (fun _ => (1 : ℝ))
  have hv : Valid I := ⟨by omega, fun j => by
    rw [pinst_rel j (Nat.zero_le _), pinst_size j (Nat.zero_le _)]
    exact ⟨by simp, one_pos⟩⟩
  have hoff : OfflineBy I (((0 : ℕ) : ℝ) * 1 + 1) := by
    refine offline_prefix one_pos (fun _ => ((0 : ℕ) : ℝ) * 1)
      (fun q => if q = 0 then 0 else if q = 1 then 1 else 2) (fun q _ => le_rfl) ?_
      (fun q _ _ => le_rfl) (fun q _ => by simp) (by simp)
    intro q q' hq hq' hne hm
    exfalso
    interval_cases q <;> interval_cases q' <;> simp_all
  refine ⟨0 + 3, I, ((0 : ℕ) : ℝ) * 1 + 1, hv, hoff, runs_exist (sleepy α) _ I hv,
    fun es hes => ?_⟩
  obtain ⟨e, he, hfin⟩ := three_chain β hβ 0 1 one_pos 1 one_pos es hes
  refine ⟨e, he, ?_⟩
  have e1 : ((0 : ℕ) : ℝ) * 1 + 1 + β 0 1 * 1 + β (0 + 1) 1 * 1 = 1 + 2 * α := by
    simp only [β]; simp; ring
  have e2 : ((0 : ℕ) : ℝ) * 1 + 1 = 1 := by simp
  rw [e1] at hfin
  rw [e2]
  have e3 : finish I e = finish (pinst 0 3 1 (fun _ => ((0 : ℕ) : ℝ) * 1) (fun _ => (1 : ℝ))) e :=
    rfl
  rw [e3]; linarith
