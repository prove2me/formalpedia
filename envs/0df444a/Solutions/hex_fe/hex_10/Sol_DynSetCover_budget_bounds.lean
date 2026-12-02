-- Prove2me | solution 1 for DynSetCover.budget_bounds
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:11:54.404689+00:00
-- url     : https://prove2.me/submissions/f44ca625-6331-4b94-8da5-4cacb8479f6c

import Mathlib
import Definitions.hex_68.hex_e0.Def_DynSetCover_Algorithm

section
namespace DynSetCover.Dev.Budget

open DynSetCover

variable {inst : Instance}

theorem charge_eq (N : ℕ) (o : Op inst) :
    charge inst N o = (if o.isHeavy then 1 else 0) + eta N * (if o.isMove then 1 else 0) := by
  cases o <;> simp [charge, Op.isHeavy, Op.isMove]

theorem eta_nonneg (N : ℕ) : 0 ≤ eta N := by unfold eta; positivity

theorem phase_charge {N : ℕ} {s : State inst} {b : ℝ} {ops : List (Op inst)} {s' : State inst}
    {b' : ℝ} (h : Phase inst N s b ops s' b') (hb : 0 ≤ b) :
    0 ≤ b' ∧ (ops.countP Op.isHeavy : ℝ) + eta N * (ops.countP Op.isMove : ℝ) = b - b' := by
  induction h with
  | refl s b => simp [hb]
  | @step s b o ops s' b' hsel hch hrest ih =>
    have hb2 : 0 ≤ b - charge inst N o := by linarith
    obtain ⟨h1, h2⟩ := ih hb2
    refine ⟨h1, ?_⟩
    rw [charge_eq] at h2
    simp only [List.countP_cons]
    by_cases hH : o.isHeavy = true <;> by_cases hM : o.isMove = true <;>
      simp [hH, hM] at h2 ⊢ <;> push_cast <;> linarith

theorem capL_pos (N : ℕ) (hN : 2 ≤ N) : 1 ≤ capL N := by
  unfold capL
  apply Nat.succ_le_of_lt
  apply Nat.clog_pos (by norm_num)
  omega

theorem symm_card_le {α : Type*} [DecidableEq α] (X Y : Finset α) (a : α) (h1 : Y ⊆ insert a X)
    (h2 : X ⊆ insert a Y) : (symmDiff X Y).card ≤ 1 := by
  have : symmDiff X Y ⊆ {a} := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
    · have := h2 hx; simp at this; rcases this with h | h
      · simp [h]
      · exact absurd h hx'
    · have := h1 hx; simp at this; rcases this with h | h
      · simp [h]
      · exact absurd h hx'
  exact (Finset.card_le_card this).trans (by simp)

theorem phys_exec (N : ℕ) (s : State inst) (o : Op inst) :
    (symmDiff (physCover inst s) (physCover inst (exec inst s o))).card ≤
      (if o.changesCopies then 1 else 0) := by
  cases o with
  | opening S r =>
    simp only [exec, Op.changesCopies, physCover, if_true]
    apply symm_card_le _ _ S
    · intro x hx; simp [Finset.image_insert] at hx ⊢; tauto
    · intro x hx; simp at hx ⊢; tauto
  | delete Q =>
    simp only [exec, Op.changesCopies, physCover, if_true]
    apply symm_card_le _ _ Q.2
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_erase] at hx
      obtain ⟨Q', ⟨_, hQ'⟩, rfl⟩ := hx
      simp only [Finset.mem_insert, Finset.mem_image]; right; exact ⟨Q', hQ', rfl⟩
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨Q', hQ', rfl⟩ := hx
      by_cases h : Q' = Q
      · simp [h]
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
        right; exact ⟨Q', ⟨h, hQ'⟩, rfl⟩
  | decCont Q e => simp [exec, Op.changesCopies, physCover]
  | startInc Q e => simp [exec, Op.changesCopies, physCover]
  | incCont Q e => simp [exec, Op.changesCopies, physCover]
  | commit Q => simp [exec, Op.changesCopies, physCover]

theorem phys_phase {N : ℕ} {s : State inst} {b : ℝ} {ops : List (Op inst)} {s' : State inst}
    {b' : ℝ} (h : Phase inst N s b ops s' b') :
    (symmDiff (physCover inst s) (physCover inst s')).card ≤ ops.countP Op.changesCopies := by
  induction h with
  | refl s b => simp
  | @step s b o ops s' b' hsel hch hrest ih =>
    have h1 := phys_exec N s o
    have htri : symmDiff (physCover inst s) (physCover inst s') ⊆
        symmDiff (physCover inst s) (physCover inst (exec inst s o)) ∪
        symmDiff (physCover inst (exec inst s o)) (physCover inst s') := by
      intro x hx
      have := symmDiff_triangle (physCover inst s) (physCover inst (exec inst s o)) (physCover inst s')
      exact this hx
    have h3 := (Finset.card_le_card htri).trans (Finset.card_union_le _ _)
    simp only [List.countP_cons]
    by_cases hc : o.changesCopies = true
    · rw [if_pos hc] at h1; rw [if_pos hc]; omega
    · rw [if_neg hc] at h1; rw [if_neg hc]; omega

theorem phys_update (ce : Fin inst.u → Fin inst.m) (s : State inst) (x : Upd inst.u) :
    (symmDiff (physCover inst s) (physCover inst (applyUpdate inst ce s x))).card ≤
      (if x.isIns then 1 else 0) := by
  cases x with
  | ins e =>
    simp only [applyUpdate, Upd.isIns, physCover, if_true]
    apply symm_card_le _ _ (ce e)
    · intro y hy; simp [Finset.image_insert] at hy ⊢; tauto
    · intro y hy; simp at hy ⊢; tauto
  | del e => simp [applyUpdate, Upd.isIns, physCover]

theorem count_changes_le (ops : List (Op inst)) :
    ops.countP Op.changesCopies ≤ ops.countP Op.isHeavy := by
  apply List.countP_mono_left
  intro o _ h
  cases o <;> simp_all [Op.changesCopies, Op.isHeavy]

end DynSetCover.Dev.Budget

namespace DynSetCover

open Dev.Budget in
theorem chk_budget_bounds (inst : Instance) (N : ℕ) (hN : 2 ≤ N) (ce : Fin inst.u → Fin inst.m)
    (hce : inst.IsCheapest ce) (s : State inst) (hs : IsBoundary inst N ce s)
    (x : Upd inst.u) (hx : UpdateOK inst N s x) (ops : List (Op inst)) (s' : State inst)
    (b' : ℝ) (hp : Phase inst N (applyUpdate inst ce s x) 2048 ops s' b') :
    ops.countP Op.isHeavy ≤ 2048 ∧
    ops.countP Op.isMove ≤ 2048 * capL N ∧
    ops.countP Op.changesCopies + (if x.isIns then 1 else 0) ≤ 2049 ∧
    ((physCover inst s' \ physCover inst s) ∪ (physCover inst s \ physCover inst s')).card ≤ 2049 := by
  obtain ⟨hb', hsum⟩ := phase_charge hp (by norm_num)
  have hL : (1 : ℝ) ≤ capL N := by exact_mod_cast capL_pos N hN
  have hη : eta N = 1 / (capL N : ℝ) := rfl
  have hH : (ops.countP Op.isHeavy : ℝ) ≤ 2048 := by
    have : 0 ≤ eta N * (ops.countP Op.isMove : ℝ) := by
      have := eta_nonneg N; positivity
    linarith
  have hH' : ops.countP Op.isHeavy ≤ 2048 := by exact_mod_cast hH
  have hM : ops.countP Op.isMove ≤ 2048 * capL N := by
    have h0 : (0 : ℝ) ≤ ops.countP Op.isHeavy := by positivity
    have h1 : eta N * (ops.countP Op.isMove : ℝ) ≤ 2048 := by linarith
    rw [hη] at h1
    have hLpos : (0 : ℝ) < capL N := by linarith
    have : (ops.countP Op.isMove : ℝ) ≤ 2048 * capL N := by
      rw [one_div, inv_mul_le_iff₀ hLpos] at h1; linarith
    exact_mod_cast this
  have hC : ops.countP Op.changesCopies ≤ 2048 := (count_changes_le ops).trans hH'
  have hI : (if x.isIns then 1 else 0) ≤ 1 := by split_ifs <;> omega
  refine ⟨hH', hM, by omega, ?_⟩
  have e1 := phys_update ce s x
  have e2 := phys_phase hp
  have htri : symmDiff (physCover inst s) (physCover inst s') ⊆
      symmDiff (physCover inst s) (physCover inst (applyUpdate inst ce s x)) ∪
      symmDiff (physCover inst (applyUpdate inst ce s x)) (physCover inst s') := by
    intro y hy
    exact symmDiff_triangle _ (physCover inst (applyUpdate inst ce s x)) _ hy
  have h3 := (Finset.card_le_card htri).trans (Finset.card_union_le _ _)
  have h4 : ((physCover inst s' \ physCover inst s) ∪ (physCover inst s \ physCover inst s')) =
      symmDiff (physCover inst s) (physCover inst s') := by
    rw [symmDiff_def]; exact Finset.union_comm _ _
  rw [h4]
  omega

end DynSetCover
end

theorem solution : type_of% @DynSetCover.chk_budget_bounds := @DynSetCover.chk_budget_bounds
