-- Prove2me | solution 1 for MindUpload.ReplayOrder.extremaOfAffineReplay
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:10:20.584594+00:00
-- url     : https://prove2.me/submissions/05d7a911-e135-4942-8862-dec7eb44f4aa

import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

def replayEval (x : ℝ) (ws : List (ℝ × ℝ)) : ℝ :=
  ws.foldl (fun y e => e.1 * y + (1 - e.1) * e.2) x

theorem replayEval_nil (x : ℝ) : replayEval x [] = x := rfl

theorem replayEval_cons (x : ℝ) (a : ℝ × ℝ) (ws : List (ℝ × ℝ)) :
    replayEval x (a :: ws) = replayEval (a.1 * x + (1 - a.1) * a.2) ws := rfl

theorem replayEval_append (x : ℝ) (l₁ l₂ : List (ℝ × ℝ)) :
    replayEval x (l₁ ++ l₂) = replayEval (replayEval x l₁) l₂ :=
  List.foldl_append

theorem prod_fst_pos {ws : List (ℝ × ℝ)} (h : ∀ e ∈ ws, 0 < e.1) :
    0 < (ws.map Prod.fst).prod := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_pos (h a (by simp))
      (ih fun e he => h e (List.mem_cons_of_mem a he))

theorem replayEval_eq (ws : List (ℝ × ℝ)) (x : ℝ) :
    replayEval x ws = (ws.map Prod.fst).prod * x + replayEval 0 ws := by
  induction ws generalizing x with
  | nil => simp [replayEval]
  | cons a ws ih =>
    have h1 := ih (x := a.1 * x + (1 - a.1) * a.2)
    have h2 := ih (x := a.1 * 0 + (1 - a.1) * a.2)
    show replayEval (a.1 * x + (1 - a.1) * a.2) ws =
      (a.1 * (ws.map Prod.fst).prod) * x +
        replayEval (a.1 * 0 + (1 - a.1) * a.2) ws
    rw [h1, h2]
    ring

theorem replayEval_mono {ws : List (ℝ × ℝ)} (h : ∀ e ∈ ws, 0 < e.1)
    {y₁ y₂ : ℝ} (hxy : y₁ ≤ y₂) :
    replayEval y₁ ws ≤ replayEval y₂ ws := by
  rw [replayEval_eq ws y₁, replayEval_eq ws y₂]
  have hp := prod_fst_pos h
  have hmul := mul_le_mul_of_nonneg_left hxy hp.le
  linarith

theorem replayEval_strictMono {ws : List (ℝ × ℝ)} (h : ∀ e ∈ ws, 0 < e.1)
    {y₁ y₂ : ℝ} (hxy : y₁ < y₂) :
    replayEval y₁ ws < replayEval y₂ ws := by
  rw [replayEval_eq ws y₁, replayEval_eq ws y₂]
  have hp := prod_fst_pos h
  have hmul := mul_lt_mul_of_pos_left hxy hp
  linarith

theorem replayEval_pair_sub (x : ℝ) (a b : ℝ × ℝ) :
    replayEval x [a, b] - replayEval x [b, a] =
      (1 - a.1) * (1 - b.1) * (b.2 - a.2) := by
  simp only [replayEval, List.foldl_cons, List.foldl_nil]
  ring

theorem replayEval_cons_max_le (m : ℝ × ℝ) (hm : 0 < m.1 ∧ m.1 < 1)
    {ws : List (ℝ × ℝ)} (hg : ∀ e ∈ ws, 0 < e.1 ∧ e.1 < 1)
    (hmax : ∀ e ∈ ws, e.2 ≤ m.2) (x : ℝ) :
    replayEval x (m :: ws) ≤ replayEval x (ws ++ [m]) := by
  revert hg hmax
  induction ws generalizing x with
  | nil =>
    intro _ _
    simp [replayEval]
  | cons e ws ih =>
    intro hg hmax
    have he := hg e (by simp)
    have hews := hmax e (by simp)
    have htail_hg : ∀ f ∈ ws, 0 < f.1 ∧ f.1 < 1 :=
      fun f hf => hg f (List.mem_cons_of_mem e hf)
    have htail_max : ∀ f ∈ ws, f.2 ≤ m.2 :=
      fun f hf => hmax f (List.mem_cons_of_mem e hf)
    have hswap : replayEval x [m, e] ≤ replayEval x [e, m] := by
      have hd := replayEval_pair_sub x m e
      have hprod : (1 - m.1) * (1 - e.1) * (e.2 - m.2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have step1 : replayEval x (m :: e :: ws) ≤ replayEval x (e :: m :: ws) := by
      have hmono := replayEval_mono (ws := ws)
        (fun f hf => (htail_hg f hf).1) hswap
      exact hmono
    have step2 : replayEval x (e :: m :: ws) ≤ replayEval x ((e :: ws) ++ [m]) := by
      have hih := ih htail_hg htail_max (x := e.1 * x + (1 - e.1) * e.2)
      simpa only [replayEval_cons, List.cons_append] using hih
    exact le_trans step1 step2

theorem replayEval_cons_min_ge (m : ℝ × ℝ) (hm : 0 < m.1 ∧ m.1 < 1)
    {ws : List (ℝ × ℝ)} (hg : ∀ e ∈ ws, 0 < e.1 ∧ e.1 < 1)
    (hmin : ∀ e ∈ ws, m.2 ≤ e.2) (x : ℝ) :
    replayEval x (ws ++ [m]) ≤ replayEval x (m :: ws) := by
  revert hg hmin
  induction ws generalizing x with
  | nil =>
    intro _ _
    simp [replayEval]
  | cons e ws ih =>
    intro hg hmin
    have he := hg e (by simp)
    have hews := hmin e (by simp)
    have htail_hg : ∀ f ∈ ws, 0 < f.1 ∧ f.1 < 1 :=
      fun f hf => hg f (List.mem_cons_of_mem e hf)
    have htail_min : ∀ f ∈ ws, m.2 ≤ f.2 :=
      fun f hf => hmin f (List.mem_cons_of_mem e hf)
    have hswap : replayEval x [e, m] ≤ replayEval x [m, e] := by
      have hd := replayEval_pair_sub x e m
      have hprod : (1 - e.1) * (1 - m.1) * (m.2 - e.2) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos
        · exact mul_nonneg (by linarith) (by linarith)
        · linarith
      linarith
    have step1 : replayEval x ((e :: ws) ++ [m]) ≤ replayEval x (e :: m :: ws) := by
      have hih := ih htail_hg htail_min (x := e.1 * x + (1 - e.1) * e.2)
      simpa only [replayEval_cons, List.cons_append] using hih
    have step2 : replayEval x (e :: m :: ws) ≤ replayEval x (m :: e :: ws) := by
      have hmono := replayEval_mono (ws := ws)
        (fun f hf => (htail_hg f hf).1) hswap
      exact hmono
    exact le_trans step1 step2

theorem exists_perm_append_max {ws : List (ℝ × ℝ)}
    (hg : ∀ e ∈ ws, 0 < e.1 ∧ e.1 < 1) (m : ℝ × ℝ) (hm : m ∈ ws)
    (hmax : ∀ e ∈ ws, e.2 ≤ m.2) :
    ∃ ws', ws'.Perm ws ∧ (∃ pre, ws' = pre ++ [m]) ∧
      ∀ x, replayEval x ws ≤ replayEval x ws' := by
  revert hg hm hmax
  induction ws with
  | nil =>
    intro _ hm _
    simp at hm
  | cons a rest ih =>
    intro hg hm hmax
    have htail_hg : ∀ e ∈ rest, 0 < e.1 ∧ e.1 < 1 :=
      fun e he => hg e (List.mem_cons_of_mem a he)
    have htail_max : ∀ e ∈ rest, e.2 ≤ m.2 :=
      fun e he => hmax e (List.mem_cons_of_mem a he)
    by_cases hmr : m ∈ rest
    · obtain ⟨rest', hperm, ⟨pre, hpre⟩, heval⟩ :=
        ih htail_hg hmr htail_max
      refine ⟨a :: rest', hperm.cons a, ⟨a :: pre, ?_⟩, ?_⟩
      · rw [hpre]
        simp
      · intro x
        exact heval _
    · have ham : a = m := by
        rcases List.mem_cons.mp hm with h | h
        · exact h.symm
        · exact absurd h hmr
      refine ⟨rest ++ [a], List.perm_append_comm, ⟨rest, by rw [ham]⟩, ?_⟩
      intro x
      have htail_max' : ∀ e ∈ rest, e.2 ≤ a.2 := by
        intro e he
        rw [ham]
        exact htail_max e he
      exact replayEval_cons_max_le a (hg a (by simp)) htail_hg htail_max' x

theorem exists_perm_append_min {ws : List (ℝ × ℝ)}
    (hg : ∀ e ∈ ws, 0 < e.1 ∧ e.1 < 1) (m : ℝ × ℝ) (hm : m ∈ ws)
    (hmin : ∀ e ∈ ws, m.2 ≤ e.2) :
    ∃ ws', ws'.Perm ws ∧ (∃ pre, ws' = pre ++ [m]) ∧
      ∀ x, replayEval x ws' ≤ replayEval x ws := by
  revert hg hm hmin
  induction ws with
  | nil =>
    intro _ hm _
    simp at hm
  | cons a rest ih =>
    intro hg hm hmin
    have htail_hg : ∀ e ∈ rest, 0 < e.1 ∧ e.1 < 1 :=
      fun e he => hg e (List.mem_cons_of_mem a he)
    have htail_min : ∀ e ∈ rest, m.2 ≤ e.2 :=
      fun e he => hmin e (List.mem_cons_of_mem a he)
    by_cases hmr : m ∈ rest
    · obtain ⟨rest', hperm, ⟨pre, hpre⟩, heval⟩ :=
        ih htail_hg hmr htail_min
      refine ⟨a :: rest', hperm.cons a, ⟨a :: pre, ?_⟩, ?_⟩
      · rw [hpre]
        simp
      · intro x
        exact heval _
    · have ham : a = m := by
        rcases List.mem_cons.mp hm with h | h
        · exact h.symm
        · exact absurd h hmr
      refine ⟨rest ++ [a], List.perm_append_comm, ⟨rest, by rw [ham]⟩, ?_⟩
      intro x
      have htail_min' : ∀ e ∈ rest, a.2 ≤ e.2 := by
        intro e he
        rw [ham]
        exact htail_min e he
      exact replayEval_cons_min_ge a (hg a (by simp)) htail_hg htail_min' x

theorem replayEval_le_of_isChain_max (ws : List (ℝ × ℝ)) :
    ∀ (events : List (ℝ × ℝ)), (∀ e ∈ events, 0 < e.1 ∧ e.1 < 1) →
      ws.Perm events → ws.IsChain (fun a b => a.2 ≤ b.2) →
      ∀ (x₀ : ℝ) (vs : List (ℝ × ℝ)), vs.Perm events →
        replayEval x₀ vs ≤ replayEval x₀ ws := by
  induction ws using List.reverseRecOn with
  | nil =>
    intro events _ hperm _ x₀ vs hvs
    have hev : events = [] :=
      List.eq_nil_of_length_eq_zero (by simpa using hperm.length_eq.symm)
    subst hev
    have hvsnil : vs = [] :=
      List.eq_nil_of_length_eq_zero (by simpa using hvs.length_eq)
    subst hvsnil
    simp [replayEval]
  | append_singleton pre z ih =>
    intro events hg hperm hchain x₀ vs hvs
    haveI : Trans (fun a b : ℝ × ℝ => a.2 ≤ b.2)
        (fun a b : ℝ × ℝ => a.2 ≤ b.2) (fun a b : ℝ × ℝ => a.2 ≤ b.2) :=
      ⟨fun h1 h2 => le_trans h1 h2⟩
    have hpair := List.isChain_iff_pairwise.mp hchain
    rw [List.pairwise_append] at hpair
    obtain ⟨hpair_pre, _, hrel⟩ := hpair
    have hchain_pre := hpair_pre.isChain
    have hz_events : z ∈ events :=
      hperm.mem_iff.mp (by simp)
    have hz := hg z hz_events
    have hg_pre : ∀ e ∈ pre, 0 < e.1 ∧ e.1 < 1 :=
      fun e he => hg e (hperm.mem_iff.mp (List.mem_append_left [z] he))
    have hmax_pre : ∀ e ∈ pre, e.2 ≤ z.2 :=
      fun e he => hrel e he z (by simp)
    have hz_vs : z ∈ vs := hvs.mem_iff.mpr hz_events
    have hg_vs : ∀ e ∈ vs, 0 < e.1 ∧ e.1 < 1 :=
      fun e he => hg e (hvs.mem_iff.mp he)
    have hmax_vs : ∀ e ∈ vs, e.2 ≤ z.2 := by
      intro e he
      have he_ws := hperm.mem_iff.mpr (hvs.mem_iff.mp he)
      rcases List.mem_append.mp he_ws with h | h
      · exact hmax_pre e h
      · have hez : e = z := by simpa using h
        subst hez
        exact le_rfl
    obtain ⟨vs', hvs'_perm, ⟨pre_vs, hvs'⟩, hvs'_eval⟩ :=
      exists_perm_append_max hg_vs z hz_vs hmax_vs
    have hpre_vs_perm : pre_vs.Perm pre := by
      have h : vs'.Perm (pre ++ [z]) :=
        hvs'_perm.trans (hvs.trans hperm.symm)
      rw [hvs'] at h
      exact (List.perm_append_right_iff [z]).mp h
    have hIH := ih pre hg_pre (List.Perm.refl pre) hchain_pre x₀ pre_vs
      hpre_vs_perm
    have hstep : replayEval x₀ vs' ≤ replayEval x₀ (pre ++ [z]) := by
      rw [hvs', replayEval_append, replayEval_append]
      have h1 : ∀ y : ℝ, replayEval y [z] = z.1 * y + (1 - z.1) * z.2 :=
        fun y => rfl
      rw [h1, h1]
      have hmul := mul_le_mul_of_nonneg_left hIH hz.1.le
      linarith
    exact le_trans (hvs'_eval x₀) hstep

theorem replayEval_ge_of_isChain_min (ws : List (ℝ × ℝ)) :
    ∀ (events : List (ℝ × ℝ)), (∀ e ∈ events, 0 < e.1 ∧ e.1 < 1) →
      ws.Perm events → ws.IsChain (fun a b => b.2 ≤ a.2) →
      ∀ (x₀ : ℝ) (vs : List (ℝ × ℝ)), vs.Perm events →
        replayEval x₀ ws ≤ replayEval x₀ vs := by
  induction ws using List.reverseRecOn with
  | nil =>
    intro events _ hperm _ x₀ vs hvs
    have hev : events = [] :=
      List.eq_nil_of_length_eq_zero (by simpa using hperm.length_eq.symm)
    subst hev
    have hvsnil : vs = [] :=
      List.eq_nil_of_length_eq_zero (by simpa using hvs.length_eq)
    subst hvsnil
    simp [replayEval]
  | append_singleton pre z ih =>
    intro events hg hperm hchain x₀ vs hvs
    haveI : Trans (fun a b : ℝ × ℝ => b.2 ≤ a.2)
        (fun a b : ℝ × ℝ => b.2 ≤ a.2) (fun a b : ℝ × ℝ => b.2 ≤ a.2) :=
      ⟨fun h1 h2 => le_trans h2 h1⟩
    have hpair := List.isChain_iff_pairwise.mp hchain
    rw [List.pairwise_append] at hpair
    obtain ⟨hpair_pre, _, hrel⟩ := hpair
    have hchain_pre := hpair_pre.isChain
    have hz_events : z ∈ events :=
      hperm.mem_iff.mp (by simp)
    have hz := hg z hz_events
    have hg_pre : ∀ e ∈ pre, 0 < e.1 ∧ e.1 < 1 :=
      fun e he => hg e (hperm.mem_iff.mp (List.mem_append_left [z] he))
    have hmin_pre : ∀ e ∈ pre, z.2 ≤ e.2 :=
      fun e he => hrel e he z (by simp)
    have hz_vs : z ∈ vs := hvs.mem_iff.mpr hz_events
    have hg_vs : ∀ e ∈ vs, 0 < e.1 ∧ e.1 < 1 :=
      fun e he => hg e (hvs.mem_iff.mp he)
    have hmin_vs : ∀ e ∈ vs, z.2 ≤ e.2 := by
      intro e he
      have he_ws := hperm.mem_iff.mpr (hvs.mem_iff.mp he)
      rcases List.mem_append.mp he_ws with h | h
      · exact hmin_pre e h
      · have hez : e = z := by simpa using h
        subst hez
        exact le_rfl
    obtain ⟨vs', hvs'_perm, ⟨pre_vs, hvs'⟩, hvs'_eval⟩ :=
      exists_perm_append_min hg_vs z hz_vs hmin_vs
    have hpre_vs_perm : pre_vs.Perm pre := by
      have h : vs'.Perm (pre ++ [z]) :=
        hvs'_perm.trans (hvs.trans hperm.symm)
      rw [hvs'] at h
      exact (List.perm_append_right_iff [z]).mp h
    have hIH := ih pre hg_pre (List.Perm.refl pre) hchain_pre x₀ pre_vs
      hpre_vs_perm
    have hstep : replayEval x₀ (pre ++ [z]) ≤ replayEval x₀ vs' := by
      rw [hvs', replayEval_append, replayEval_append]
      have h1 : ∀ y : ℝ, replayEval y [z] = z.1 * y + (1 - z.1) * z.2 :=
        fun y => rfl
      rw [h1, h1]
      have hmul := mul_le_mul_of_nonneg_left hIH hz.1.le
      linarith
    exact le_trans hstep (hvs'_eval x₀)

theorem isChain_of_optimal_max {events ws : List (ℝ × ℝ)} (x₀ : ℝ)
    (hg : ∀ e ∈ events, 0 < e.1 ∧ e.1 < 1) (hperm : ws.Perm events)
    (hopt : ∀ vs : List (ℝ × ℝ), vs.Perm events →
      replayEval x₀ vs ≤ replayEval x₀ ws) :
    ws.IsChain (fun a b => a.2 ≤ b.2) := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b l₁ l₂ hws
  by_contra hnot
  have hlt : b.2 < a.2 := not_le.mp hnot
  have ha_mem : a ∈ ws := by
    rw [hws]
    exact List.mem_append_right l₁ (by simp)
  have hb_mem : b ∈ ws := by
    rw [hws]
    exact List.mem_append_right l₁ (by simp)
  have ha := hg a (hperm.mem_iff.mp ha_mem)
  have hb := hg b (hperm.mem_iff.mp hb_mem)
  have hg_l₂ : ∀ e ∈ l₂, 0 < e.1 := by
    intro e he
    have he_ws : e ∈ ws := by
      rw [hws]
      exact List.mem_append_right l₁
        (List.mem_cons_of_mem a (List.mem_cons_of_mem b he))
    exact (hg e (hperm.mem_iff.mp he_ws)).1
  have hperm' : (l₁ ++ ([b, a] ++ l₂)).Perm events := by
    have hp : (l₁ ++ ([b, a] ++ l₂)).Perm ws := by
      rw [hws]
      exact (List.Perm.swap a b l₂).append_left l₁
    exact hp.trans hperm
  have hopt' := hopt (l₁ ++ ([b, a] ++ l₂)) hperm'
  have ew : replayEval x₀ ws =
      replayEval (replayEval (replayEval x₀ l₁) [a, b]) l₂ := by
    rw [hws]
    show replayEval x₀ (l₁ ++ ([a, b] ++ l₂)) = _
    rw [replayEval_append x₀ l₁ ([a, b] ++ l₂),
      replayEval_append (replayEval x₀ l₁) [a, b] l₂]
  have ew' : replayEval x₀ (l₁ ++ ([b, a] ++ l₂)) =
      replayEval (replayEval (replayEval x₀ l₁) [b, a]) l₂ := by
    rw [replayEval_append x₀ l₁ ([b, a] ++ l₂),
      replayEval_append (replayEval x₀ l₁) [b, a] l₂]
  have hpair_strict :
      replayEval (replayEval x₀ l₁) [a, b] <
        replayEval (replayEval x₀ l₁) [b, a] := by
    have hd := replayEval_pair_sub (replayEval x₀ l₁) a b
    have hprod : (1 - a.1) * (1 - b.1) * (b.2 - a.2) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hsuff := replayEval_strictMono hg_l₂ hpair_strict
  linarith

theorem isChain_of_optimal_min {events ws : List (ℝ × ℝ)} (x₀ : ℝ)
    (hg : ∀ e ∈ events, 0 < e.1 ∧ e.1 < 1) (hperm : ws.Perm events)
    (hopt : ∀ vs : List (ℝ × ℝ), vs.Perm events →
      replayEval x₀ ws ≤ replayEval x₀ vs) :
    ws.IsChain (fun a b => b.2 ≤ a.2) := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b l₁ l₂ hws
  by_contra hnot
  have hlt : a.2 < b.2 := not_le.mp hnot
  have ha_mem : a ∈ ws := by
    rw [hws]
    exact List.mem_append_right l₁ (by simp)
  have hb_mem : b ∈ ws := by
    rw [hws]
    exact List.mem_append_right l₁ (by simp)
  have ha := hg a (hperm.mem_iff.mp ha_mem)
  have hb := hg b (hperm.mem_iff.mp hb_mem)
  have hg_l₂ : ∀ e ∈ l₂, 0 < e.1 := by
    intro e he
    have he_ws : e ∈ ws := by
      rw [hws]
      exact List.mem_append_right l₁
        (List.mem_cons_of_mem a (List.mem_cons_of_mem b he))
    exact (hg e (hperm.mem_iff.mp he_ws)).1
  have hperm' : (l₁ ++ ([b, a] ++ l₂)).Perm events := by
    have hp : (l₁ ++ ([b, a] ++ l₂)).Perm ws := by
      rw [hws]
      exact (List.Perm.swap a b l₂).append_left l₁
    exact hp.trans hperm
  have hopt' := hopt (l₁ ++ ([b, a] ++ l₂)) hperm'
  have ew : replayEval x₀ ws =
      replayEval (replayEval (replayEval x₀ l₁) [a, b]) l₂ := by
    rw [hws]
    show replayEval x₀ (l₁ ++ ([a, b] ++ l₂)) = _
    rw [replayEval_append x₀ l₁ ([a, b] ++ l₂),
      replayEval_append (replayEval x₀ l₁) [a, b] l₂]
  have ew' : replayEval x₀ (l₁ ++ ([b, a] ++ l₂)) =
      replayEval (replayEval (replayEval x₀ l₁) [b, a]) l₂ := by
    rw [replayEval_append x₀ l₁ ([b, a] ++ l₂),
      replayEval_append (replayEval x₀ l₁) [b, a] l₂]
  have hpair_strict :
      replayEval (replayEval x₀ l₁) [b, a] <
        replayEval (replayEval x₀ l₁) [a, b] := by
    have hd := replayEval_pair_sub (replayEval x₀ l₁) a b
    have hprod : 0 < (1 - a.1) * (1 - b.1) * (b.2 - a.2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hsuff := replayEval_strictMono hg_l₂ hpair_strict
  linarith

theorem exists_isChain_perm_max (events : List (ℝ × ℝ)) :
    ∃ ws : List (ℝ × ℝ), ws.Perm events ∧ ws.IsChain (fun a b => a.2 ≤ b.2) := by
  classical
  haveI : IsTrans (ℝ × ℝ) (fun a b : ℝ × ℝ => a.2 ≤ b.2) :=
    ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  haveI : Std.Total (fun a b : ℝ × ℝ => a.2 ≤ b.2) :=
    ⟨fun a b => le_total a.2 b.2⟩
  exact ⟨events.insertionSort _, List.perm_insertionSort _ events,
    (List.pairwise_insertionSort _ events).isChain⟩

theorem exists_isChain_perm_min (events : List (ℝ × ℝ)) :
    ∃ ws : List (ℝ × ℝ), ws.Perm events ∧ ws.IsChain (fun a b => b.2 ≤ a.2) := by
  classical
  haveI : IsTrans (ℝ × ℝ) (fun a b : ℝ × ℝ => b.2 ≤ a.2) :=
    ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  haveI : Std.Total (fun a b : ℝ × ℝ => b.2 ≤ a.2) :=
    ⟨fun a b => le_total b.2 a.2⟩
  exact ⟨events.insertionSort _, List.perm_insertionSort _ events,
    (List.pairwise_insertionSort _ events).isChain⟩

theorem prod_fst_eq_of_perm {l₁ l₂ : List (ℝ × ℝ)} (h : l₁.Perm l₂) :
    (l₁.map Prod.fst).prod = (l₂.map Prod.fst).prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [List.map_cons, List.prod_cons, ih]
  | swap a b l =>
    simp only [List.map_cons, List.prod_cons]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem solution
    (events : List (ℝ × ℝ)) (x₀ : ℝ) (dir : Bool)
    (hg : ∀ e ∈ events, 0 < e.1 ∧ e.1 < 1) :
    let eval := fun (x : ℝ) (ws : List (ℝ × ℝ)) =>
      ws.foldl (fun y e => e.1 * y + (1 - e.1) * e.2) x
    let optimal := fun ws : List (ℝ × ℝ) =>
      ∀ vs : List (ℝ × ℝ), vs.Perm events →
        if dir then eval x₀ vs ≤ eval x₀ ws else eval x₀ ws ≤ eval x₀ vs
    (∃ ws : List (ℝ × ℝ), ws.Perm events ∧ optimal ws) ∧
    (∀ ws : List (ℝ × ℝ), ws.Perm events →
      (optimal ws ↔ ws.IsChain (fun a b => if dir then a.2 ≤ b.2 else b.2 ≤ a.2))) ∧
    (∀ vs ws : List (ℝ × ℝ), vs.Perm events → ws.Perm events → ∀ x y : ℝ,
      eval x vs - eval x ws = eval y vs - eval y ws) := by
  refine ⟨?_, ?_, ?_⟩
  · cases dir with
    | true =>
      obtain ⟨ws, hperm, hchain⟩ := exists_isChain_perm_max events
      refine ⟨ws, hperm, ?_⟩
      intro vs hvs
      show replayEval x₀ vs ≤ replayEval x₀ ws
      exact replayEval_le_of_isChain_max ws events hg hperm hchain x₀ vs hvs
    | false =>
      obtain ⟨ws, hperm, hchain⟩ := exists_isChain_perm_min events
      refine ⟨ws, hperm, ?_⟩
      intro vs hvs
      show replayEval x₀ ws ≤ replayEval x₀ vs
      exact replayEval_ge_of_isChain_min ws events hg hperm hchain x₀ vs hvs
  · intro ws hperm
    constructor
    · intro hopt
      cases dir with
      | true =>
        show ws.IsChain (fun a b => a.2 ≤ b.2)
        apply isChain_of_optimal_max x₀ hg hperm
        intro vs hvs
        exact hopt vs hvs
      | false =>
        show ws.IsChain (fun a b => b.2 ≤ a.2)
        apply isChain_of_optimal_min x₀ hg hperm
        intro vs hvs
        exact hopt vs hvs
    · intro hchain
      intro vs hvs
      cases dir with
      | true =>
        show replayEval x₀ vs ≤ replayEval x₀ ws
        exact replayEval_le_of_isChain_max ws events hg hperm hchain x₀ vs hvs
      | false =>
        show replayEval x₀ ws ≤ replayEval x₀ vs
        exact replayEval_ge_of_isChain_min ws events hg hperm hchain x₀ vs hvs
  · intro vs ws hvs hws x y
    show replayEval x vs - replayEval x ws = replayEval y vs - replayEval y ws
    have hprod : (vs.map Prod.fst).prod = (ws.map Prod.fst).prod :=
      prod_fst_eq_of_perm (hvs.trans hws.symm)
    rw [replayEval_eq vs x, replayEval_eq ws x, replayEval_eq vs y,
      replayEval_eq ws y, hprod]
    ring
