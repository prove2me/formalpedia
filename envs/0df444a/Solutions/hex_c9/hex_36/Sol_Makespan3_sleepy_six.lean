-- Prove2me | solution 1 for Makespan3.sleepy_six
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-29T18:24:31.221819+00:00
-- url     : https://prove2.me/submissions/db2c89de-ae82-47c1-8232-3940ff34e430

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_4a.hex_8a.Thm_Makespan3_runs_exist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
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

theorem avoid3 {i g : ℕ} (hg : 4 ≤ g) (a b c : Fin (i + g)) :
    ∃ j : Fin (i + g), i ≤ j.val ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c := by
  by_contra hc
  push Not at hc
  have h0 := hc ⟨i, by omega⟩ (by simp)
  have h1 := hc ⟨i + 1, by omega⟩ (by simp)
  have h2 := hc ⟨i + 2, by omega⟩ (by simp)
  have h3 := hc ⟨i + 3, by omega⟩ (by simp)
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2 h3
  omega

theorem fin3_cover : ∀ a b c m : Fin 3, a ≠ b → b ≠ c → a ≠ c → m = a ∨ m = b ∨ m = c := by
  decide

theorem one_le_of_strict {r : LockRule} {ρ : ℝ} (hS : StrictBound r ρ) : 1 ≤ ρ := by
  let I : Instance 1 := ⟨fun _ => 0, fun _ => 1⟩
  have hv : Valid I := ⟨by norm_num, fun _ => ⟨le_rfl, one_pos⟩⟩
  obtain ⟨es, hes⟩ := hS.1 1 I hv
  have hne : (initial 1).pending ≠ [] := by simp [initial]
  obtain ⟨e, es', rfl, c, -⟩ := exec_cons hes hne
  have hoff : OfflineBy I 1 := ⟨⟨fun _ => 0, fun _ => 0⟩, ⟨fun _ => le_rfl,
    fun a b hab => absurd (Subsingleton.elim a b) hab⟩, fun _ => by simp [I]⟩
  have := hS.2 1 I hv 1 hoff _ hes e (by simp)
  have hr : (0 : ℝ) ≤ e.time := c.released
  unfold finish at this
  show (1 : ℝ) ≤ ρ
  have : (1 : ℝ) ≤ ρ * 1 := by
    have h1 : I.size e.job = 1 := rfl
    linarith
  linarith

theorem limit_eta {A ρ P : ℝ} (h : ∀ η > 0, ∃ T0, 0 ≤ T0 ∧ T0 ≤ η ∧ A ≤ ρ * (T0 + P) + η) :
    A ≤ ρ * P := by
  by_contra hc
  push Not at hc
  obtain ⟨T0, h0, h1, h2⟩ := h ((A - ρ * P) / (|ρ| + 2)) (by
    apply div_pos <;> linarith [abs_nonneg ρ])
  have hk : (|ρ| + 2) * ((A - ρ * P) / (|ρ| + 2)) = A - ρ * P := by
    field_simp
  have e1 : ρ * T0 ≤ |ρ| * T0 := mul_le_mul_of_nonneg_right (le_abs_self ρ) h0
  have e2 : |ρ| * T0 ≤ |ρ| * ((A - ρ * P) / (|ρ| + 2)) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg ρ)
  have e3 : 0 < (A - ρ * P) / (|ρ| + 2) := by apply div_pos <;> linarith [abs_nonneg ρ]
  nlinarith


theorem pend_step {n : ℕ} {r : LockRule} {I : Instance n} {s : State n} {e : Event n}
    {Pj : Fin n → Prop} (hp : ∀ j, j ∈ s.pending ↔ Pj j) (hnd : s.pending.Nodup) :
    (∀ j, j ∈ (afterDispatch r I s e).pending ↔ Pj j ∧ j ≠ e.job) ∧
      (afterDispatch r I s e).pending.Nodup := by
  refine ⟨fun j => ?_, hnd.erase _⟩
  show j ∈ s.pending.erase e.job ↔ _
  rw [hnd.mem_erase_iff, hp]; tauto

theorem ready_after {n : ℕ} {r : LockRule} {I : Instance n} {s : State n} {e : Event n}
    (m : Machine) : (afterDispatch r I s e).ready m =
      if m = e.machine then e.time + I.size e.job else s.ready m := rfl

theorem third_machine : ∀ a b : Machine, ∃ c : Machine, c ≠ a ∧ c ≠ b := by decide

theorem fin3_cover' : ∀ a b c m : Fin 3, a ≠ b → a ≠ c → b ≠ c → m = a ∨ m = b ∨ m = c := by
  decide

theorem off_six {i : ℕ} {δ T0 lam D ε P : ℝ} (hδ0 : 0 < δ) (hT0 : T0 = (i : ℝ) * δ)
    (hT00 : 0 ≤ T0) (hlam : 0 < lam) (hε : 0 < ε) (hDx : 62500/203401 ≤ D)
    (hlamP : lam * (140901/203401) = P) :
    OfflineBy (pinst i 6 δ
      (fun q => if q ≤ 1 then T0 else if q ≤ 3 then T0 + ε else T0 + lam * D + ε)
      (fun q => if q ≤ 1 then lam * (62500/203401) else
        if q = 2 then lam * (250/451) else if q = 3 then lam * (201/451) else P))
      (T0 + ε + lam * (1 + D - 62500/203401)) := by
  have hlD : 62500/203401 * lam ≤ lam * D := by nlinarith
  refine offline_prefix hδ0
    (fun q => if q ≤ 1 then T0 else if q = 2 then T0 + ε else if q = 3 then T0 + ε + lam * (250/451)
      else T0 + lam * D + ε)
    (fun q => if q = 0 ∨ q = 4 then 0 else if q = 1 ∨ q = 5 then 1 else 2) ?_ ?_ ?_ ?_ ?_
  · intro q hq; interval_cases q <;> simp <;> nlinarith
  · intro q q' hq hq' hne hm
    interval_cases q <;> interval_cases q' <;> simp at hne hm ⊢ <;>
      first | (left; nlinarith) | (right; nlinarith)
  · intro q hq hm; interval_cases q <;> simp at hm ⊢ <;> nlinarith
  · intro q hq; interval_cases q <;> simp <;> nlinarith
  · nlinarith


set_option maxHeartbeats 1000000 in
theorem six_chain (β : ℕ → ℝ → ℝ) (hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1)
    (m : ℝ) (hm : m ≤ 1/4) (i : ℕ)
    (hb : ∀ j p, i ≤ j → j ≤ i + 2 → 0 < p → 49/250 ≤ β j p ∧ β j p ≤ m)
    (P : ℝ) (hP : 0 < P) (lam : ℝ) (hlam : lam = P / (140901/203401))
    (D : ℝ) (hD : D = max (62500/203401) (m * (1 + 62500/203401)))
    (δ : ℝ) (hδ0 : 0 < δ) (ε : ℝ) (hε0 : 0 < ε) (hεl : ε ≤ lam / 100)
    (T0 : ℝ) (hT0 : T0 = (i : ℝ) * δ) (es : List (Event (i + 6)))
    (hes : Runs (adaptive β) (pinst i 6 δ
      (fun q => if q ≤ 1 then T0 else if q ≤ 3 then T0 + ε else T0 + lam * D + ε)
      (fun q => if q ≤ 1 then lam * (62500/203401) else
        if q = 2 then lam * (250/451) else if q = 3 then lam * (201/451) else P)) es) :
    ∃ e ∈ es, T0 + lam * (1 + 62500/203401 + β (i + 4) P * (140901/203401)) ≤
      finish (pinst i 6 δ
      (fun q => if q ≤ 1 then T0 else if q ≤ 3 then T0 + ε else T0 + lam * D + ε)
      (fun q => if q ≤ 1 then lam * (62500/203401) else
        if q = 2 then lam * (250/451) else if q = 3 then lam * (201/451) else P)) e := by
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlamP : lam * (140901/203401) = P := by rw [hlam]; field_simp
  have hDx : 62500/203401 ≤ D := hD ▸ le_max_left _ _
  have hmX : m * (lam * (62500/203401)) ≤ 1/4 * (lam * (62500/203401)) :=
    mul_le_mul_of_nonneg_right hm (by positivity)
  have hmB : m * (lam * (250/451)) ≤ 1/4 * (lam * (250/451)) :=
    mul_le_mul_of_nonneg_right hm (by positivity)
  have hmC : m * (lam * (201/451)) ≤ 1/4 * (lam * (201/451)) :=
    mul_le_mul_of_nonneg_right hm (by positivity)
  have hmD : lam * (m * (1 + 62500/203401)) ≤ lam * D :=
    mul_le_mul_of_nonneg_left (hD ▸ le_max_right _ _) hlam0.le
  have hDm : m * (1 + 62500/203401) ≤ D := hD ▸ le_max_right _ _
  have hm0 : 49/250 ≤ m := (hb i 1 le_rfl (by omega) one_pos).1.trans (hb i 1 le_rfl (by omega) one_pos).2
  have hD2 : D < 2 * (62500/203401) := by rw [hD]; apply max_lt <;> nlinarith
  obtain ⟨y, hy⟩ : ∃ y, y = β (i + 4) P := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ (hβ _ P hP).1
  have hT00 : 0 ≤ T0 := by rw [hT0]; positivity
  let rr : ℕ → ℝ := fun q => if q ≤ 1 then T0 else if q ≤ 3 then T0 + ε else T0 + lam * D + ε
  let zz : ℕ → ℝ := fun q => if q ≤ 1 then lam * (62500/203401) else
    if q = 2 then lam * (250/451) else if q = 3 then lam * (201/451) else P
  let I := pinst i 6 δ rr zz
  have r01 : ∀ j : Fin (i + 6), i ≤ j.val → j.val - i ≤ 1 → I.release j = T0 := by
    intro j h h'; rw [pinst_rel j h]; simp only [rr]; rw [if_pos h']
  have r23 : ∀ j : Fin (i + 6), i ≤ j.val → 2 ≤ j.val - i → j.val - i ≤ 3 →
      I.release j = T0 + ε := by
    intro j h h' h''; rw [pinst_rel j h]; simp only [rr]; rw [if_neg (by omega), if_pos h'']
  have r45 : ∀ j : Fin (i + 6), i ≤ j.val → 4 ≤ j.val - i →
      I.release j = T0 + lam * D + ε := by
    intro j h h'; rw [pinst_rel j h]; simp only [rr]; rw [if_neg (by omega), if_neg (by omega)]
  have z01 : ∀ j : Fin (i + 6), i ≤ j.val → j.val - i ≤ 1 →
      I.size j = lam * (62500/203401) := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]; rw [if_pos h']
  have z2 : ∀ j : Fin (i + 6), i ≤ j.val → j.val - i = 2 → I.size j = lam * (250/451) := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]; rw [if_neg (by omega), if_pos h']
  have z3 : ∀ j : Fin (i + 6), i ≤ j.val → j.val - i = 3 → I.size j = lam * (201/451) := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]
    rw [if_neg (by omega), if_neg (by omega), if_pos h']
  have z45 : ∀ j : Fin (i + 6), i ≤ j.val → 4 ≤ j.val - i → I.size j = P := by
    intro j h h'; rw [pinst_size j h]; simp only [zz]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hlD : 0 ≤ lam * D := by nlinarith
  have hv : Valid I := ⟨by omega, fun j => by
    by_cases h : j.val < i
    · rw [(pinst_pre j h).1, (pinst_pre j h).2]; exact ⟨le_rfl, hδ0⟩
    · push Not at h
      rcases (show j.val - i ≤ 1 ∨ j.val - i = 2 ∨ j.val - i = 3 ∨ 4 ≤ j.val - i by omega)
        with h' | h' | h' | h'
      · rw [r01 j h h', z01 j h h']; exact ⟨hT00, by positivity⟩
      · rw [r23 j h (by omega) (by omega), z2 j h h']; exact ⟨by linarith, by positivity⟩
      · rw [r23 j h (by omega) (by omega), z3 j h h']; exact ⟨by linarith, by positivity⟩
      · rw [r45 j h h', z45 j h h']; exact ⟨by linarith, hP⟩⟩
  have hr : ∀ k h t j, I.size j = δ →
      0 ≤ adaptive β (i + 6) I k h t j ∧ adaptive β (i + 6) I k h t j ≤ 1 := by
    intro k h t j hj
    show 0 ≤ β k (I.size j) ∧ β k (I.size j) ≤ 1
    rw [hj]; exact hβ k δ hδ0
  have hpost' : ∀ j : Fin (i + 6), i ≤ j.val → T0 ≤ I.release j := by
    intro j h
    rcases (show j.val - i ≤ 1 ∨ (2 ≤ j.val - i ∧ j.val - i ≤ 3) ∨ 4 ≤ j.val - i by omega)
      with h' | h' | h'
    · rw [r01 j h h']
    · rw [r23 j h h'.1 h'.2]; linarith
    · rw [r45 j h h']; linarith
  obtain ⟨pre, post, s, hsplit, -, hpost, hinv⟩ :=
    prefix_phase (T0 := T0) hδ0 hT0.symm.le (fun j h => pinst_pre j h) hpost'
      hr i 0 _ es (by omega) (inv_initial i 6 δ) hes
  have hp0 := inv_pending hinv
  have hnd0 := hinv.2.2.2.1
  have hcnt : s.count = i := hinv.1
  have hready : ∀ m, s.ready m ≤ T0 := fun m => by rw [hT0]; exact hinv.2.1 m
  have hlock : s.lockEnd ≤ T0 := by rw [hT0]; exact hinv.2.2.1
  -- notation
  have hX : 0 < lam * (62500/203401) := by positivity
  have ha2 : (49/250) * (lam * (62500/203401)) + lam * (250/451) = 2 * (lam * (62500/203401)) := by
    ring
  have hlD2 : lam * D < 2 * (lam * (62500/203401)) := by nlinarith
  have hlD1 : lam * (62500/203401) ≤ lam * D := by nlinarith
  have hlDm : m * (lam * (62500/203401) + lam * (250/451) + lam * (201/451)) ≤ lam * D := by
    nlinarith
  -- dispatch 1
  have hj0 : (⟨i, by omega⟩ : Fin (i + 6)) ∈ s.pending := (hp0 _).2 le_rfl
  obtain ⟨e1, es1, rfl, c1, rest1⟩ := exec_cons hpost (List.ne_nil_of_mem hj0)
  have g1 := (hp0 e1.job).1 c1.pending
  have t1 : e1.time = T0 := by
    apply le_antisymm
    · have := c1.earliest _ hj0 0
      rw [r01 _ le_rfl (by simp)] at this
      exact this.trans (max_le le_rfl (max_le (hready 0) hlock))
    · have := c1.released
      rcases (show e1.job.val - i ≤ 1 ∨ (2 ≤ e1.job.val - i ∧ e1.job.val - i ≤ 3) ∨
        4 ≤ e1.job.val - i by omega) with h | h | h
      · rw [r01 _ g1 h] at this; exact this
      · rw [r23 _ g1 h.1 h.2] at this; linarith
      · rw [r45 _ g1 h] at this; linarith
  have q1 : e1.job.val - i ≤ 1 := by
    by_contra h; push Not at h
    have := c1.released
    rcases (show 2 ≤ e1.job.val - i ∧ e1.job.val - i ≤ 3 ∨ 4 ≤ e1.job.val - i by omega)
      with h' | h'
    · rw [r23 _ g1 h'.1 h'.2, t1] at this; linarith
    · rw [r45 _ g1 h', t1] at this; linarith
  have s1 : I.size e1.job = lam * (62500/203401) := z01 _ g1 q1
  have b1 := hb i (I.size e1.job) le_rfl (by omega) (by rw [s1]; exact hX)
  rw [s1] at b1
  obtain ⟨u1, hu1⟩ : ∃ u, u = β i (lam * (62500/203401)) := ⟨_, rfl⟩
  rw [← hu1] at b1
  have L1 : (afterDispatch (adaptive β) I s e1).lockEnd = T0 + u1 * (lam * (62500/203401)) := by
    rw [adaptive_lock, hcnt, s1, t1, ← hu1]
  obtain ⟨hp1, hnd1⟩ := pend_step (e := e1) (r := adaptive β) (I := I) hp0 hnd0
  have R1 : ∀ m', (afterDispatch (adaptive β) I s e1).ready m' =
      if m' = e1.machine then T0 + lam * (62500/203401) else s.ready m' := by
    intro m'; rw [ready_after, t1, s1]
  have uX1 : u1 * (lam * (62500/203401)) ≤ m * (lam * (62500/203401)) :=
    mul_le_mul_of_nonneg_right b1.2 hX.le
  have uX0 : 49/250 * (lam * (62500/203401)) ≤ u1 * (lam * (62500/203401)) :=
    mul_le_mul_of_nonneg_right b1.1 hX.le
  -- dispatch 2: the job b at the end of the first lock
  have hj2 : (⟨i + 2, by omega⟩ : Fin (i + 6)) ∈ (afterDispatch (adaptive β) I s e1).pending :=
    (hp1 _).2 ⟨by simp, fun h => by rw [← h] at q1; simp at q1⟩
  obtain ⟨e2, es2, rfl, c2, rest2⟩ := exec_cons rest1 (List.ne_nil_of_mem hj2)
  obtain ⟨g2, n21⟩ := (hp1 e2.job).1 c2.pending
  obtain ⟨m', hm'1, -⟩ := third_machine e1.machine e1.machine
  have t2 : e2.time = T0 + u1 * (lam * (62500/203401)) := by
    apply le_antisymm
    · have := c2.earliest _ hj2 m'
      rw [r23 _ (by simp) (by simp) (by simp), R1, if_neg hm'1, L1] at this
      exact this.trans (max_le (by linarith) (max_le (by linarith [hready m']) le_rfl))
    · have := c2.lockExpired; rw [L1] at this; exact this
  have q2 : e2.job.val - i = 2 := by
    have hl := c2.longest _ hj2 (by rw [r23 _ (by simp) (by simp) (by simp), t2]; linarith)
    rw [z2 _ (by simp) (by simp)] at hl
    have hrel := c2.released
    have hne : e2.job.val ≠ e1.job.val := fun h => n21 (Fin.ext h)
    rcases (show e2.job.val - i ≤ 1 ∨ e2.job.val - i = 2 ∨ e2.job.val - i = 3 ∨
        4 ≤ e2.job.val - i by omega) with h | h | h | h
    · rw [z01 _ g2 h] at hl; linarith
    · exact h
    · rw [z3 _ g2 h] at hl; linarith
    · rw [r45 _ g2 h, t2] at hrel; linarith
  have s2 : I.size e2.job = lam * (250/451) := z2 _ g2 q2
  have b2 := hb (i + 1) (I.size e2.job) (by omega) (by omega) (by rw [s2]; positivity)
  rw [s2] at b2
  obtain ⟨u2, hu2⟩ : ∃ u, u = β (i + 1) (lam * (250/451)) := ⟨_, rfl⟩
  rw [← hu2] at b2
  have L2 : (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2).lockEnd =
      e2.time + u2 * (lam * (250/451)) := by
    rw [adaptive_lock, adaptive_count, hcnt, s2, ← hu2]
  have uB1 : u2 * (lam * (250/451)) ≤ m * (lam * (250/451)) :=
    mul_le_mul_of_nonneg_right b2.2 (by positivity)
  have uB0 : 49/250 * (lam * (250/451)) ≤ u2 * (lam * (250/451)) :=
    mul_le_mul_of_nonneg_right b2.1 (by positivity)
  have m21 : e2.machine ≠ e1.machine := by
    intro h; have := c2.machineReady; rw [R1, if_pos h, t2] at this; linarith
  obtain ⟨hp2, hnd2⟩ := pend_step (e := e2) (r := adaptive β) (I := I) hp1 hnd1
  have R2 : ∀ m', (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2).ready m' =
      if m' = e2.machine then e2.time + lam * (250/451) else
        if m' = e1.machine then T0 + lam * (62500/203401) else s.ready m' := by
    intro m'; rw [ready_after, s2, R1]
  -- dispatch 3: the job 1 - b at the end of the second lock
  have hj3 : (⟨i + 3, by omega⟩ : Fin (i + 6)) ∈
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I s e1) e2).pending :=
    (hp2 _).2 ⟨⟨by show i ≤ i + 3; omega, fun h => by rw [← h] at q1; simp at q1⟩,
      fun h => by rw [← h] at q2; simp at q2⟩
  obtain ⟨e3, es3, rfl, c3, rest3⟩ := exec_cons rest2 (List.ne_nil_of_mem hj3)
  obtain ⟨⟨g3, n31⟩, n32⟩ := (hp2 e3.job).1 c3.pending
  obtain ⟨m'', hm''1, hm''2⟩ := third_machine e1.machine e2.machine
  have t3 : e3.time = e2.time + u2 * (lam * (250/451)) := by
    apply le_antisymm
    · have := c3.earliest _ hj3 m''
      rw [r23 _ (by simp) (by simp) (by simp), R2, if_neg hm''2, if_neg hm''1, L2] at this
      exact this.trans (max_le (by linarith) (max_le (by linarith [hready m'']) le_rfl))
    · have := c3.lockExpired; rw [L2] at this; exact this
  have q3 : e3.job.val - i = 3 := by
    have hl := c3.longest _ hj3 (by rw [r23 _ (by simp) (by simp) (by simp), t3, t2]; linarith)
    rw [z3 _ (by simp) (by simp)] at hl
    have hrel := c3.released
    have h1 : e3.job.val ≠ e1.job.val := fun h => n31 (Fin.ext h)
    have h2 : e3.job.val ≠ e2.job.val := fun h => n32 (Fin.ext h)
    rcases (show e3.job.val - i ≤ 1 ∨ e3.job.val - i = 3 ∨ 4 ≤ e3.job.val - i by omega)
      with h | h | h
    · rw [z01 _ g3 h] at hl; linarith
    · exact h
    · rw [r45 _ g3 h, t3, t2] at hrel; linarith
  have s3 : I.size e3.job = lam * (201/451) := z3 _ g3 q3
  have b3 := hb (i + 2) (I.size e3.job) (by omega) le_rfl (by rw [s3]; positivity)
  rw [s3] at b3
  obtain ⟨u3, hu3⟩ : ∃ u, u = β (i + 2) (lam * (201/451)) := ⟨_, rfl⟩
  rw [← hu3] at b3
  have L3 : (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3).lockEnd = e3.time + u3 * (lam * (201/451)) := by
    rw [adaptive_lock, adaptive_count, adaptive_count, hcnt, s3, ← hu3]
  have uC1 : u3 * (lam * (201/451)) ≤ m * (lam * (201/451)) :=
    mul_le_mul_of_nonneg_right b3.2 (by positivity)
  have uC0 : 49/250 * (lam * (201/451)) ≤ u3 * (lam * (201/451)) :=
    mul_le_mul_of_nonneg_right b3.1 (by positivity)
  have m31 : e3.machine ≠ e1.machine := by
    intro h; have := c3.machineReady
    rw [R2, if_neg (by rw [h]; exact Ne.symm m21), if_pos h, t3, t2] at this
    have e1' := mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ lam * (62500/203401) by positivity)
    have e2' := mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ lam * (250/451) by positivity)
    linarith
  have m32 : e3.machine ≠ e2.machine := by
    intro h; have := c3.machineReady; rw [R2, if_pos h, t3] at this; linarith
  obtain ⟨hp3, hnd3⟩ := pend_step (e := e3) (r := adaptive β) (I := I) hp2 hnd2
  have R3 : ∀ m', (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3).ready m' =
      if m' = e3.machine then e3.time + lam * (201/451) else
        if m' = e2.machine then e2.time + lam * (250/451) else
          if m' = e1.machine then T0 + lam * (62500/203401) else s.ready m' := by
    intro m'; rw [ready_after, s3, R2]
  -- dispatch 4: the second job of size x, on the first machine
  obtain ⟨j4, hj4v, hj4n⟩ : ∃ j4 : Fin (i + 6), j4.val - i ≤ 1 ∧ i ≤ j4.val ∧ j4 ≠ e1.job := by
    by_cases h : (⟨i, by omega⟩ : Fin (i + 6)) = e1.job
    · exact ⟨⟨i + 1, by omega⟩, by simp, by simp, fun h' => by
        rw [← h] at h'; simp [Fin.ext_iff] at h'⟩
    · exact ⟨⟨i, by omega⟩, by simp, le_rfl, h⟩
  have hj4 : j4 ∈ (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3).pending :=
    (hp3 _).2 ⟨⟨⟨hj4n.1, hj4n.2⟩,
      fun h => by have := congrArg Fin.val h; omega⟩,
      fun h => by have := congrArg Fin.val h; omega⟩
  obtain ⟨e4, es4, rfl, c4, rest4⟩ := exec_cons rest3 (List.ne_nil_of_mem hj4)
  obtain ⟨⟨⟨g4, n41⟩, n42⟩, n43⟩ := (hp3 e4.job).1 c4.pending
  have t4u : e4.time ≤ T0 + lam * D := by
    have := c4.earliest _ hj4 e1.machine
    rw [r01 _ hj4n.1 hj4v, R3, if_neg (Ne.symm m31), if_neg (Ne.symm m21), if_pos rfl, L3] at this
    exact this.trans (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have q4 : e4.job.val - i ≤ 1 := by
    have hrel := c4.released
    have h1 : e4.job.val ≠ e1.job.val := fun h => n41 (Fin.ext h)
    have h2 : e4.job.val ≠ e2.job.val := fun h => n42 (Fin.ext h)
    have h3 : e4.job.val ≠ e3.job.val := fun h => n43 (Fin.ext h)
    by_contra h; push Not at h
    rw [r45 _ g4 (by omega)] at hrel; linarith
  have s4 : I.size e4.job = lam * (62500/203401) := z01 _ g4 q4
  have m41 : e4.machine = e1.machine := by
    have hr4 := c4.machineReady
    rw [R3] at hr4
    rcases fin3_cover' e1.machine e2.machine e3.machine e4.machine (Ne.symm m21)
      (Ne.symm m31) (Ne.symm m32) with h | h | h
    · exact h
    · rw [if_neg (by rw [h]; exact Ne.symm m32), if_pos h, t2] at hr4; linarith
    · rw [if_pos h, t3, t2] at hr4; linarith
  have t4l : T0 + lam * (62500/203401) ≤ e4.time := by
    have hr4 := c4.machineReady
    rw [R3, if_neg (by rw [m41]; exact Ne.symm m31), if_neg (by rw [m41]; exact Ne.symm m21),
      if_pos m41] at hr4
    exact hr4
  obtain ⟨hp4, hnd4⟩ := pend_step (e := e4) (r := adaptive β) (I := I) hp3 hnd3
  have R4 : ∀ m', 2 * (lam * (62500/203401)) + T0 ≤ (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3) e4).ready m' := by
    intro m'
    rw [ready_after, s4, R3]
    rcases fin3_cover' e1.machine e2.machine e3.machine m' (Ne.symm m21)
      (Ne.symm m31) (Ne.symm m32) with h | h | h
    · rw [if_pos (h.trans m41.symm)]; linarith
    · rw [if_neg (by rw [h, m41]; exact m21), if_neg (by rw [h]; exact Ne.symm m32), if_pos h,
        t2]; linarith
    · rw [if_neg (by rw [h, m41]; exact m31), if_pos h, t3, t2]; linarith
  -- dispatches 5 and 6: the two batch jobs
  have hq4 : ∀ j : Fin (i + 6), 4 ≤ j.val - i → j ≠ e1.job ∧ j ≠ e2.job ∧ j ≠ e3.job ∧
      j ≠ e4.job := by
    intro j hj
    refine ⟨fun h => by rw [← h] at q1; omega, fun h => by rw [← h] at q2; omega,
      fun h => by rw [← h] at q3; omega, fun h => by rw [← h] at q4; omega⟩
  have hj5 : (⟨i + 4, by omega⟩ : Fin (i + 6)) ∈ (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3) e4).pending := by
    obtain ⟨a1, a2, a3, a4⟩ := hq4 ⟨i + 4, by omega⟩ (by simp)
    exact (hp4 _).2 ⟨⟨⟨⟨by show i ≤ i + 4; omega, a1⟩, a2⟩, a3⟩, a4⟩
  obtain ⟨e5, es5, rfl, c5, rest5⟩ := exec_cons rest4 (List.ne_nil_of_mem hj5)
  obtain ⟨⟨⟨⟨g5, n51⟩, n52⟩, n53⟩, n54⟩ := (hp4 e5.job).1 c5.pending
  have q5 : 4 ≤ e5.job.val - i := by
    have h1 : e5.job.val ≠ e1.job.val := fun h => n51 (Fin.ext h)
    have h2 : e5.job.val ≠ e2.job.val := fun h => n52 (Fin.ext h)
    have h3 : e5.job.val ≠ e3.job.val := fun h => n53 (Fin.ext h)
    have h4 : e5.job.val ≠ e4.job.val := fun h => n54 (Fin.ext h)
    omega
  have s5 : I.size e5.job = P := z45 _ g5 q5
  have t5 : 2 * (lam * (62500/203401)) + T0 ≤ e5.time := (R4 _).trans c5.machineReady
  have L5 : (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3) e4) e5).lockEnd = e5.time + y * P := by
    rw [adaptive_lock, adaptive_count, adaptive_count, adaptive_count, adaptive_count, hcnt, s5,
      ← hy]
  obtain ⟨hp5, -⟩ := pend_step (e := e5) (r := adaptive β) (I := I) hp4 hnd4
  obtain ⟨j6, hj6a, hj6b⟩ : ∃ j6 : Fin (i + 6), 4 ≤ j6.val - i ∧ j6 ≠ e5.job := by
    by_cases h : (⟨i + 4, by omega⟩ : Fin (i + 6)) = e5.job
    · exact ⟨⟨i + 5, by omega⟩, by simp, fun h' => by
        rw [← h] at h'; simp [Fin.ext_iff] at h'⟩
    · exact ⟨⟨i + 4, by omega⟩, by simp, h⟩
  have hj6 : j6 ∈ (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I (afterDispatch (adaptive β) I
      (afterDispatch (adaptive β) I s e1) e2) e3) e4) e5).pending := by
    obtain ⟨a1, a2, a3, a4⟩ := hq4 j6 hj6a
    exact (hp5 _).2 ⟨⟨⟨⟨⟨by omega, a1⟩, a2⟩, a3⟩, a4⟩, hj6b⟩
  obtain ⟨e6, es6, rfl, c6, -⟩ := exec_cons rest5 (List.ne_nil_of_mem hj6)
  obtain ⟨⟨⟨⟨⟨g6, n61⟩, n62⟩, n63⟩, n64⟩, -⟩ := (hp5 e6.job).1 c6.pending
  have q6 : 4 ≤ e6.job.val - i := by
    have h1 : e6.job.val ≠ e1.job.val := fun h => n61 (Fin.ext h)
    have h2 : e6.job.val ≠ e2.job.val := fun h => n62 (Fin.ext h)
    have h3 : e6.job.val ≠ e3.job.val := fun h => n63 (Fin.ext h)
    have h4 : e6.job.val ≠ e4.job.val := fun h => n64 (Fin.ext h)
    omega
  have s6 : I.size e6.job = P := z45 _ g6 q6
  have t6 : e5.time + y * P ≤ e6.time := by
    have := c6.lockExpired; rw [L5] at this; exact this
  refine ⟨e6, by rw [hsplit]; simp, ?_⟩
  show _ ≤ e6.time + I.size e6.job
  rw [s6, ← hy, ← hlamP]
  rw [← hlamP] at t6
  linarith

end Makespan3.AdaptivePrefix

open Makespan3.AdaptivePrefix in
theorem solution (α : ℝ) (h0 : 49/250 ≤ α) (h1 : α ≤ 47/200) :
    ForcedLower (sleepy α) (1 + 62500/203401 + α * (1 - 62500/203401)) := by
  intro ρ hρ
  let β : ℕ → ℝ → ℝ := fun _ _ => α
  have hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1 := fun _ _ _ => ⟨by linarith, by linarith⟩
  have hD : (62500/203401 : ℝ) = max (62500/203401) (α * (1 + 62500/203401)) :=
    (max_eq_left (by linarith)).symm
  have hlam : (1 : ℝ) = (140901/203401) / (140901/203401) := by norm_num
  have hgap : 0 < 1 + 62500/203401 + α * (1 - 62500/203401) - ρ := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 100) ((1 + 62500/203401 + α * (1 - 62500/203401) - ρ) /
    (2 * (|ρ| + 1))) := ⟨_, rfl⟩
  have hρ1 : 0 < |ρ| + 1 := by positivity
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by norm_num) (by positivity)
  have hεl : ε ≤ 1 / 100 := hε ▸ min_le_left _ _
  have hεg : ε * (2 * (|ρ| + 1)) ≤ 1 + 62500/203401 + α * (1 - 62500/203401) - ρ := by
    have := min_le_right (1 / 100 : ℝ) ((1 + 62500/203401 + α * (1 - 62500/203401) - ρ) /
      (2 * (|ρ| + 1)))
    rw [← hε, le_div_iff₀ (by positivity)] at this; exact this
  have hT0 : (0 : ℝ) = ((0 : ℕ) : ℝ) * 1 := by simp
  let I := pinst 0 6 1
      (fun q => if q ≤ 1 then (0 : ℝ) else if q ≤ 3 then 0 + ε else 0 + 1 * (62500/203401) + ε)
      (fun q => if q ≤ 1 then 1 * (62500/203401) else
        if q = 2 then 1 * (250/451) else if q = 3 then 1 * (201/451) else (140901/203401 : ℝ))
  have hoff : OfflineBy I (0 + ε + 1 * (1 + 62500/203401 - 62500/203401)) :=
    off_six one_pos hT0 le_rfl one_pos hε0 le_rfl (by norm_num)
  have hv : Valid I := ⟨by omega, fun j => by
    rw [pinst_rel j (Nat.zero_le _), pinst_size j (Nat.zero_le _)]
    constructor
    · split_ifs <;> linarith
    · split_ifs <;> norm_num⟩
  refine ⟨0 + 6, I, 0 + ε + 1 * (1 + 62500/203401 - 62500/203401), hv, hoff,
    runs_exist (sleepy α) _ I hv, fun es hes => ?_⟩
  obtain ⟨e, he, hfin⟩ := six_chain β hβ α (by linarith) 0 (fun _ _ _ _ _ => ⟨h0, le_rfl⟩)
    (140901/203401) (by norm_num) 1 hlam _ hD 1 one_pos ε hε0 (by linarith) 0 hT0 es hes
  refine ⟨e, he, lt_of_lt_of_le ?_ hfin⟩
  have hρε : ρ * ε ≤ |ρ| * ε := mul_le_mul_of_nonneg_right (le_abs_self ρ) hε0.le
  have hy : β (0 + 4) (140901/203401) = α := rfl
  rw [hy]
  linarith
