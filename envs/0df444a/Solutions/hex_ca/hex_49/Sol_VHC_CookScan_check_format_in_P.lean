-- Prove2me | solution 1 for VHC.CookScan.check_format_in_P
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T20:09:11.603532+00:00
-- url     : https://prove2.me/submissions/f2891a6e-edbd-47c2-9072-54b8be607dfa

import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P

namespace VHC.CookScan
open CookPvsNP
variable {A Q : Type} [Fintype Q] (D : DFA A Q)

noncomputable abbrev machine : TM A := by
  classical
  exact {
    Q := Q ⊕ Bool
    q₀ := Sum.inl D.start
    qaccept := Sum.inr true
    qreject := Sum.inr false
    accept_ne_reject := by simp
    δ := fun q a => match q, a with
      | .inl p, some x => (.inl (D.step p x), some x, .right)
      | .inl p, none => (.inr (decide (p ∈ D.accept)), none, .right)
      | .inr b, t => (.inr b, t, .right)
  }

def cfg (q : Q) (left : List (Option A)) (xs : List A) :
    Cfg A (Q ⊕ Bool) :=
  ⟨.inl q, left, (xs.map some).headD none, (xs.map some).tail⟩

open Classical in
theorem scan (q : Q) (l : List (Option A)) (xs : List A) :
    ((machine D).run (xs.length + 1) (cfg q l xs)).state =
      Sum.inr (decide (D.evalFrom q xs ∈ D.accept)) := by
  classical
  induction xs generalizing q l with
  | nil => by_cases h : q ∈ D.accept <;> simp [cfg, TM.run, TM.step, TM.IsHalting, machine,h]
  | cons x xs ih =>
    unfold TM.run
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (machine D).step (cfg q l (x :: xs)) = cfg (D.step q x) (some x :: l) xs := by
      simp [TM.step, TM.IsHalting, cfg, machine]
    rw [e]
    exact ih (D.step q x) (some x :: l)

theorem stable {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) (h : M.IsHalting c) (n : ℕ) :
    M.run n c = c := by
  apply Function.iterate_fixed
  simp [TM.step, h]

theorem acceptsAt {Γ : Type} (M : TM Γ) (x : List Γ) (t : ℕ) (h : M.HaltsWithin t x) :
    M.Accepts x ↔ (M.run t (M.init x)).state = M.qaccept := by
  refine ⟨?_, fun e => ⟨t,e⟩⟩
  rintro ⟨n,hn⟩
  rcases le_total n t with hnt | htn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnt
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply]
    exact (congrArg Cfg.state (stable M _ (Or.inl hn) d)).trans hn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le htn
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply] at hn
    exact (congrArg Cfg.state (stable M _ h d)).symm.trans hn

theorem dfa_in_P [Fintype A] : (D.accepts : Lang A) ∈ P A := by
  classical
  refine ⟨A, inferInstance, Function.Embedding.refl A, machine D, 1, ?_, ?_⟩
  · intro w
    simp only [pow_one, Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change (machine D).IsHalting ((machine D).run (w.length + 1) (cfg D.start [] w))
    unfold TM.IsHalting
    rw [hs]
    by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
  · intro w
    simp only [Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change ((machine D).run (w.length + 1) ((machine D).init w)).state = _ at hs
    have hh : (machine D).HaltsWithin (w.length + 1) w := by
      unfold TM.HaltsWithin TM.IsHalting
      rw [hs]
      by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
    change D.evalFrom D.start w ∈ D.accept ↔ (machine D).Accepts w
    rw [acceptsAt _ _ _ hh, hs]
    change _ ↔ Sum.inr (α := Q) _ = .inr true
    simp

end VHC.CookScan


namespace VHC.CookScan
variable {A B : Type}
private abbrev Tape (A B : Type) := Option (A ⊕ B)
private def lhs (w : List A) : List (Tape A B) := w.map (some ∘ Sum.inl)
private def rhs (y : List B) : List (Tape A B) := y.map (some ∘ Sum.inr)

-- The four states scan the instance, the existential certificate, the
-- universal certificate, or an irreparably malformed prefix.
private inductive Phase where
  | inst | ex | all | dead
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.inst,.ex,.all,.dead}
  complete := by intro x; cases x <;> simp

private def formatDFA : DFA (Tape A B) Phase where
  start := .inst
  accept := {.all}
  step
    | .inst, some (.inl _) => .inst
    | .inst, none => .ex
    | .ex, some (.inr _) => .ex
    | .ex, none => .all
    | .all, some (.inr _) => .all
    | _, _ => .dead

private def suffix : Phase → List (Tape A B) → Prop
  | .inst, s => ∃ w y z, s = lhs w ++ none :: (rhs y ++ none :: rhs z)
  | .ex, s => ∃ y z, s = rhs y ++ none :: rhs z
  | .all, s => ∃ z, s = rhs z
  | .dead, _ => False

private theorem suffix_step (p : Phase) (a : Tape A B) (s : List (Tape A B)) :
    suffix p (a :: s) ↔ suffix (formatDFA.step p a) s := by
  cases p with
  | dead => cases a <;> simp [formatDFA, suffix]
  | inst =>
    constructor
    · rintro ⟨w,y,z,h⟩
      cases w with
      | nil => simp [lhs] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨y,z,rfl⟩
      | cons x w => simp [lhs] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨w,y,z,rfl⟩
    · cases a with
      | none => rintro ⟨y,z,rfl⟩; exact ⟨[],y,z,rfl⟩
      | some a => cases a with
        | inl x => rintro ⟨w,y,z,rfl⟩; exact ⟨x::w,y,z,rfl⟩
        | inr x => exact False.elim
  | ex =>
    constructor
    · rintro ⟨y,z,h⟩
      cases y with
      | nil => simp [rhs] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨z,rfl⟩
      | cons x y => simp [rhs] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨y,z,rfl⟩
    · cases a with
      | none => rintro ⟨z,rfl⟩; exact ⟨[],z,rfl⟩
      | some a => cases a with
        | inl x => exact False.elim
        | inr x => rintro ⟨y,z,rfl⟩; exact ⟨x::y,z,rfl⟩
  | all =>
    constructor
    · rintro ⟨z,h⟩
      cases z with
      | nil => simp [rhs] at h
      | cons x z => simp [rhs] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨z,rfl⟩
    · cases a with
      | none => exact False.elim
      | some a => cases a with
        | inl x => exact False.elim
        | inr x => rintro ⟨z,rfl⟩; exact ⟨x::z,rfl⟩

private theorem format_correct (s : List (Tape A B)) (p : Phase) :
    formatDFA.evalFrom p s ∈ (formatDFA (A := A) (B := B)).accept ↔ suffix p s := by
  induction s generalizing p with
  | nil => cases p <;> simp [formatDFA, suffix, rhs]
  | cons a s ih => rw [DFA.evalFrom_cons, ih, suffix_step]

theorem check_format_in_P [Fintype A] [Fintype B] :
    BudgetCoreExchange.checkLang₂ (fun (_ : List A) (_ _ : List B) => True)
      ∈ CookPvsNP.P (Option (A ⊕ B)) := by
  have e : BudgetCoreExchange.checkLang₂ (fun (_ : List A) (_ _ : List B) => True) =
      (formatDFA.accepts : CookPvsNP.Lang (Tape A B)) := by
    ext s
    change (∃ w y z, True ∧ _) ↔ formatDFA.evalFrom .inst s ∈ (formatDFA (A := A) (B := B)).accept
    rw [format_correct]
    simp [suffix, lhs, rhs]
  rw [e]
  exact dfa_in_P _

end VHC.CookScan

theorem solution {A B : Type} [Fintype A] [Fintype B] : BudgetCoreExchange.checkLang₂ (fun (_ : List A) (_ _ : List B) => True) ∈ CookPvsNP.P (Option (A ⊕ B)) := VHC.CookScan.check_format_in_P
