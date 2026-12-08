-- Prove2me | solution 1 for MNLStability.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T20:56:01.982051+00:00
-- url     : https://prove2.me/submissions/320b7226-0d8c-4f54-92fe-1c4155de2491

import Mathlib
import Definitions.hex_1b.hex_69.Def_MNLStability_IsLaw
import Definitions.hex_42.hex_01.Def_MNLStability_Inst
import Definitions.hex_3b.hex_da.Def_MNLStability_expX
import Definitions.hex_79.hex_65.Def_MNLStability_opt
import Definitions.hex_e1.hex_ba.Def_MNLStability_ptas
import Theorems.hex_d2.hex_ee.Thm_MNLStability_lemma_3
import Theorems.hex_5c.hex_b1.Thm_MNLStability_lemma_4
import Theorems.hex_46.hex_77.Thm_MNLStability_lemma_5
import Theorems.hex_1c.hex_fe.Thm_MNLStability_theorem_3
import Theorems.hex_38.hex_23.Thm_MNLStability_evaluation_oracle
import Theorems.hex_50.hex_7d.Thm_MNLStability_dp_regime

open scoped ENNReal BigOperators
open MNLStability

namespace SolTheorem1

/-! ### Part 1: Shift-equivariance and probabilistic/support specs for `Prog` -/

private lemma pmf_toOuterMeasure_le_one {α : Type} (q : PMF α) (A : Set α) :
    q.toOuterMeasure A ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe q]
  exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self A _ x

private def ShiftEquiv {α : Type} (p : Prog α) : Prop :=
  ∀ s, p.run s = (p.run 0).map (fun x => (x.1, x.2 + s))

private lemma ShiftEquiv_pure {α : Type} (a : α) : ShiftEquiv (pure a : Prog α) := by
  intro s
  show PMF.pure (a, s) = (PMF.pure (a, 0)).bind (PMF.pure ∘ fun x => (x.1, x.2 + s))
  rw [PMF.pure_bind]; simp

private lemma ShiftEquiv_charge (k : ℕ) : ShiftEquiv (charge k) := by
  intro s
  show PMF.pure ((), s + k) = (PMF.pure ((), 0 + k)).bind (PMF.pure ∘ fun x => (x.1, x.2 + s))
  rw [PMF.pure_bind]; simp [add_comm]

private lemma ShiftEquiv_opn {α : Type} (k : ℕ) (a : α) : ShiftEquiv (opn k a) := by
  intro s
  have hrun : ∀ t, (opn k a).run t = PMF.pure (a, t + k) := fun t => by
    show (PMF.pure ((), t + k)).bind (fun x => PMF.pure (a, x.2)) = PMF.pure (a, t + k)
    rw [PMF.pure_bind]
  rw [hrun s, hrun 0]
  show PMF.pure (a, s + k) = (PMF.pure (a, 0 + k)).bind (PMF.pure ∘ fun x => (x.1, x.2 + s))
  rw [PMF.pure_bind]; simp [add_comm]

private lemma ShiftEquiv_lift {α : Type} (q : PMF α) : ShiftEquiv (StateT.lift q : Prog α) := by
  intro s
  show q.map (fun a => (a, s)) = (q.map (fun a => (a, 0))).map (fun x => (x.1, x.2 + s))
  rw [PMF.map_comp]; congr 1; funext a; simp

private lemma ShiftEquiv_bind {α β : Type} {p : Prog α} {f : α → Prog β}
    (hp : ShiftEquiv p) (hf : ∀ a, ShiftEquiv (f a)) : ShiftEquiv (p >>= f) := by
  intro s
  show (p.run s).bind (fun x => (f x.1).run x.2) =
    ((p.run 0).bind (fun x => (f x.1).run x.2)).map (fun y => (y.1, y.2 + s))
  rw [hp s, PMF.bind_map, PMF.map_bind]
  congr 1; funext x
  dsimp only [Function.comp]
  rw [hf x.1 (x.2 + s), hf x.1 x.2, PMF.map_comp]
  congr 1; funext y; simp [add_assoc]

private lemma ShiftEquiv_foldP {α β : Type} (l : List α) (f : β → α → Prog β) (b : β)
    (hf : ∀ b' a, ShiftEquiv (f b' a)) : ShiftEquiv (foldP l f b) := by
  induction l generalizing b with
  | nil => exact ShiftEquiv_pure b
  | cons a t ih =>
      exact ShiftEquiv_bind (ShiftEquiv_charge 1) fun _ =>
        ShiftEquiv_bind (hf b a) fun b' => ih b'

private lemma ShiftEquiv_foldSubsets {α β : Type} (l : List α) (f : β → List α → Prog β) (b : β)
    (hf : ∀ b' s, ShiftEquiv (f b' s)) : ShiftEquiv (foldSubsets l f b) := by
  induction l generalizing b f with
  | nil => exact hf b []
  | cons a t ih =>
      exact ShiftEquiv_bind (ShiftEquiv_charge 1) fun _ =>
        ShiftEquiv_bind (ih f b hf) fun b' =>
          ih (fun b'' s => f b'' (a :: s)) b' (fun b'' s => hf b'' (a :: s))

private lemma ShiftEquiv_foldComps {β : Type} :
    ∀ (k B : ℕ) (f : β → List ℕ → Prog β) (b : β),
      (∀ b' s, ShiftEquiv (f b' s)) → ShiftEquiv (foldComps k B f b)
  | 0, _, _f, b, hf => hf b []
  | k + 1, B, f, b, hf =>
      ShiftEquiv_foldP _ _ b fun b' x =>
        ShiftEquiv_foldComps k (B - x) (fun b'' s => f b'' (x :: s)) b' (fun b'' s => hf b'' (x :: s))

private lemma ShiftEquiv_foldNoninc {β : Type} :
    ∀ (k : ℕ) (lo hi : ℤ) (f : β → List ℤ → Prog β) (b : β),
      (∀ b' s, ShiftEquiv (f b' s)) → ShiftEquiv (foldNoninc k lo hi f b)
  | 0, _, _, _f, b, hf => hf b []
  | k + 1, lo, _hi, f, b, hf =>
      ShiftEquiv_foldP _ _ b fun b' x =>
        ShiftEquiv_foldNoninc k lo x (fun b'' s => f b'' (x :: s)) b' (fun b'' s => hf b'' (x :: s))

private lemma ShiftEquiv_powP (x : ℝ) : ∀ m : ℕ, ShiftEquiv (powP x m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      unfold powP
      by_cases h0 : m = 0
      · rw [dif_pos h0]; exact ShiftEquiv_opn _ _
      · rw [dif_neg h0]
        exact ShiftEquiv_bind (ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num)))
          fun _ => ShiftEquiv_opn _ _

private lemma ShiftEquiv_drawGeom (g : ℝ) : ShiftEquiv (drawGeom g) :=
  ShiftEquiv_bind (ShiftEquiv_charge 1) fun _ => ShiftEquiv_lift _

private lemma ShiftEquiv_drawCat (p : List ℝ) : ShiftEquiv (drawCat p) :=
  ShiftEquiv_bind (ShiftEquiv_charge _) fun _ => ShiftEquiv_lift _

private lemma ShiftEquiv_dpSolve {n : ℕ} (wts : Weights n) (r : Fin n → ℝ) (pM : ℕ →₀ ℝ) (C : ℕ) :
    ShiftEquiv (dpSolve wts r pM C) := by
  unfold dpSolve
  refine ShiftEquiv_bind (ShiftEquiv_opn _ _) fun supp =>
    ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun st i => ?_) fun tabs =>
      ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun acc i =>
        ShiftEquiv_bind (ShiftEquiv_opn _ _) fun _ => ShiftEquiv_opn _ _) fun _ =>
        ShiftEquiv_pure _
  refine ShiftEquiv_bind (ShiftEquiv_opn _ _) fun p =>
    ShiftEquiv_bind ?_ fun g =>
      ShiftEquiv_bind (ShiftEquiv_opn _ _) fun ri =>
        ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun acc c =>
          ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun b u => ShiftEquiv_opn _ _) fun _ =>
            ShiftEquiv_opn _ _) fun _ => ShiftEquiv_opn _ _
  unfold gRow
  refine ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun T m => ?_) fun _ => ShiftEquiv_opn _ _
  refine ShiftEquiv_bind ?_ fun _ => ShiftEquiv_bind (ShiftEquiv_opn _ _) fun _ => ShiftEquiv_opn _ _
  unfold binRow
  exact ShiftEquiv_bind (ShiftEquiv_powP _ _) fun _ =>
    ShiftEquiv_bind (ShiftEquiv_opn _ _) fun _ =>
      ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun _ _ => ShiftEquiv_opn _ _) fun _ =>
        ShiftEquiv_pure _

private lemma ShiftEquiv_family {n : ℕ} (r : Fin n → ℝ) (ord : List (Fin n)) (C : ℕ) (ε : ℝ) :
    ShiftEquiv (family r ord C ε) := by
  unfold family
  refine ShiftEquiv_bind (ShiftEquiv_opn _ _) fun stop => ?_
  split_ifs
  · exact ShiftEquiv_pure _
  · refine ShiftEquiv_bind (ShiftEquiv_opn _ _) fun tiny => ?_
    split_ifs
    · exact ShiftEquiv_opn _ _
    · exact ShiftEquiv_bind (ShiftEquiv_opn _ _) fun e =>
        ShiftEquiv_bind (ShiftEquiv_opn _ _) fun J =>
        ShiftEquiv_bind (ShiftEquiv_opn _ _) fun Hl =>
        ShiftEquiv_bind (ShiftEquiv_opn _ _) fun L =>
        ShiftEquiv_bind (ShiftEquiv_opn _ _) fun r1 =>
        ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun _ _ => ShiftEquiv_opn _ _) fun rs =>
        ShiftEquiv_bind (ShiftEquiv_opn _ _) fun B =>
        ShiftEquiv_bind (ShiftEquiv_opn _ _) fun lo =>
        ShiftEquiv_bind (ShiftEquiv_opn _ _) fun hi =>
        ShiftEquiv_foldSubsets _ _ _ fun acc Λ =>
          ShiftEquiv_foldP _ _ acc fun acc a =>
            ShiftEquiv_bind (ShiftEquiv_opn _ _) fun Rt =>
              ShiftEquiv_foldComps _ _ _ acc fun acc μ =>
                ShiftEquiv_foldNoninc _ _ _ _ acc fun acc ν => by
                  unfold emitCandidate
                  refine ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun _ _ => ShiftEquiv_opn _ _) fun ts =>
                    ShiftEquiv_bind (ShiftEquiv_opn _ _) fun ks => ?_
                  cases ks with
                  | none => exact ShiftEquiv_pure _
                  | some ks => exact ShiftEquiv_bind (ShiftEquiv_opn _ _) fun _ => ShiftEquiv_opn _ _

private lemma ShiftEquiv_estimate {n : ℕ} (wts : Weights n) (r : Fin n → ℝ) (pM : ℕ →₀ ℝ)
    (U : Fin n → ℕ) (e δh : ℝ) : ShiftEquiv (estimate wts r pM U e δh) := by
  unfold estimate
  refine ShiftEquiv_bind (ShiftEquiv_opn _ _) fun supp =>
    ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun _ _ => ShiftEquiv_opn _ _) fun P1 =>
    ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun _ _ => ShiftEquiv_opn _ _) fun nU =>
    ShiftEquiv_bind (ShiftEquiv_opn _ _) fun triv => ?_
  split_ifs
  · exact ShiftEquiv_pure _
  · refine ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun _ _ => ShiftEquiv_opn _ _) fun wmax =>
      ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun _ _ => ShiftEquiv_opn _ _) fun wmin =>
      ShiftEquiv_bind (ShiftEquiv_opn _ _) fun q =>
      ShiftEquiv_bind (ShiftEquiv_opn _ _) fun ζ =>
      ShiftEquiv_bind (ShiftEquiv_opn _ _) fun pos =>
      ShiftEquiv_bind (ShiftEquiv_opn _ _) fun masses =>
      ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun acc _ => ?_) fun total =>
        ShiftEquiv_opn _ _
    refine ShiftEquiv_bind (ShiftEquiv_drawCat _) fun k =>
      ShiftEquiv_bind (ShiftEquiv_opn _ _) fun m =>
      ShiftEquiv_bind ?_ fun Y => ShiftEquiv_opn _ _
    unfold simulate
    refine ShiftEquiv_bind (ShiftEquiv_foldP _ _ _ fun st _ => ?_) fun _ => ShiftEquiv_pure _
    unfold simRound
    split_ifs
    · exact ShiftEquiv_opn _ _
    · refine ShiftEquiv_bind (ShiftEquiv_opn _ _) fun S =>
        ShiftEquiv_bind (ShiftEquiv_opn _ _) fun wS =>
        ShiftEquiv_bind (ShiftEquiv_opn _ _) fun ended => ?_
      split_ifs
      · exact ShiftEquiv_opn _ _
      · refine ShiftEquiv_bind (ShiftEquiv_opn _ _) fun g =>
          ShiftEquiv_bind (ShiftEquiv_drawGeom _) fun T =>
          ShiftEquiv_bind (ShiftEquiv_opn _ _) fun late => ?_
        split_ifs
        · exact ShiftEquiv_opn _ _
        · refine ShiftEquiv_bind (ShiftEquiv_opn _ _) fun masses =>
            ShiftEquiv_bind (ShiftEquiv_drawCat _) fun k => ?_
          cases S[k]? with
          | none => exact ShiftEquiv_opn _ _
          | some i => exact ShiftEquiv_opn _ _

private lemma pmf_toOuterMeasure_add_compl {α : Type} (q : PMF α) (A : Set α) :
    q.toOuterMeasure A + q.toOuterMeasure Aᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  have hpt : ∀ x, A.indicator q x + Aᶜ.indicator q x = q x := by
    intro x
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]
  simp_rw [hpt, PMF.tsum_coe]

private lemma pmf_compl_le_ofReal {α : Type} (q : PMF α) (A : Set α) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : 1 - δ ≤ (q.toOuterMeasure A).toReal) :
    q.toOuterMeasure Aᶜ ≤ ENNReal.ofReal δ := by
  have hsum := pmf_toOuterMeasure_add_compl q A
  have h1 : q.toOuterMeasure A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one q A)
  have h2 : q.toOuterMeasure Aᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one q Aᶜ)
  have hreal : (q.toOuterMeasure A).toReal + (q.toOuterMeasure Aᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add h1 h2, hsum, ENNReal.toReal_one]
  exact (ENNReal.le_ofReal_iff_toReal_le h2 hδ).2 (by linarith)

private lemma pmf_ge_of_compl_le {α : Type} (q : PMF α) (A : Set α) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : q.toOuterMeasure Aᶜ ≤ ENNReal.ofReal δ) :
    1 - δ ≤ (q.toOuterMeasure A).toReal := by
  have hsum := pmf_toOuterMeasure_add_compl q A
  have h1 : q.toOuterMeasure A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one q A)
  have h2 : q.toOuterMeasure Aᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one q Aᶜ)
  have hreal : (q.toOuterMeasure A).toReal + (q.toOuterMeasure Aᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add h1 h2, hsum, ENNReal.toReal_one]
  have hle : (q.toOuterMeasure Aᶜ).toReal ≤ δ := (ENNReal.le_ofReal_iff_toReal_le h2 hδ).1 h
  linarith

private lemma pmf_compl_zero_of_support {α : Type} (q : PMF α) (P : α → Prop)
    (h : ∀ x ∈ q.support, P x) : q.toOuterMeasure {x | ¬ P x} = 0 := by
  rw [PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_eq_zero.2 fun x => ?_
  by_cases hx : x ∈ q.support
  · simp [Set.indicator_of_notMem (show x ∉ {x | ¬ P x} from not_not.2 (h x hx))]
  · have hq0 : q x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [Set.indicator, hq0]

private def ProbSpec {α : Type} (p : Prog α) (Good : α → Prop) (Supp : α → ℕ → Prop) (err : ℝ≥0∞) :
    Prop :=
  ∀ s, (∀ x ∈ (p.run s).support, s ≤ x.2 ∧ Supp x.1 (x.2 - s)) ∧
       (p.run s).toOuterMeasure {x | ¬ Good x.1} ≤ err

private lemma ProbSpec_of_ShiftEquiv {α : Type} {p : Prog α} {Good : α → Prop}
    {Supp : α → ℕ → Prop} {err : ℝ≥0∞}
    (hsh : ShiftEquiv p)
    (hsupp : ∀ x ∈ (p.run 0).support, Supp x.1 x.2)
    (herr : (p.run 0).toOuterMeasure {x | ¬ Good x.1} ≤ err) :
    ProbSpec p Good Supp err := by
  intro s
  constructor
  · intro x hx
    rw [hsh s, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨Nat.le_add_left s y.2, by simpa using hsupp y hy⟩
  · rw [hsh s, PMF.toOuterMeasure_map_apply]
    exact herr

private lemma ProbSpec_pure {α : Type} {a : α} {Good : α → Prop} {Supp : α → ℕ → Prop}
    (hG : Good a) (hS : Supp a 0) : ProbSpec (pure a) Good Supp 0 := by
  intro s
  have hrun : (pure a : Prog α).run s = PMF.pure (a, s) := rfl
  constructor
  · intro x hx
    rw [hrun, PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [hx]; exact ⟨le_rfl, by simpa using hS⟩
  · refine le_of_eq (pmf_compl_zero_of_support _ _ fun x hx => ?_)
    rw [hrun, PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [hx]; exact hG

private lemma ProbSpec_charge {k : ℕ} {Supp : Unit → ℕ → Prop} (hS : Supp () k) :
    ProbSpec (charge k) (fun _ => True) Supp 0 := by
  intro s
  have hrun : (charge k).run s = PMF.pure ((), s + k) := rfl
  constructor
  · intro x hx
    rw [hrun, PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [hx]; exact ⟨Nat.le_add_right s k, by simpa using hS⟩
  · exact le_of_eq (pmf_compl_zero_of_support _ _ fun _ _ => trivial)

private lemma ProbSpec_opn {α : Type} {k : ℕ} {a : α} {Good : α → Prop} {Supp : α → ℕ → Prop}
    (hG : Good a) (hS : Supp a k) : ProbSpec (opn k a) Good Supp 0 := by
  intro s
  have hrun : (opn k a).run s = PMF.pure (a, s + k) := by
    show (PMF.pure ((), s + k)).bind (fun x => PMF.pure (a, x.2)) = PMF.pure (a, s + k)
    rw [PMF.pure_bind]
  constructor
  · intro x hx
    rw [hrun, PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [hx]; exact ⟨Nat.le_add_right s k, by simpa using hS⟩
  · refine le_of_eq (pmf_compl_zero_of_support _ _ fun x hx => ?_)
    rw [hrun, PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [hx]; exact hG

private lemma ProbSpec_weaken {α : Type} {p : Prog α}
    {Good₁ Good₂ : α → Prop} {Supp₁ Supp₂ : α → ℕ → Prop} {err₁ err₂ : ℝ≥0∞}
    (hp : ProbSpec p Good₁ Supp₁ err₁)
    (hG : ∀ a c, Supp₁ a c → Good₁ a → Good₂ a)
    (hS : ∀ a c, Supp₁ a c → Supp₂ a c)
    (herr : err₁ ≤ err₂) : ProbSpec p Good₂ Supp₂ err₂ := by
  intro s
  rcases hp s with ⟨hsupp, hfail⟩
  constructor
  · intro x hx
    rcases hsupp x hx with ⟨hle, hs⟩
    exact ⟨hle, hS x.1 (x.2 - s) hs⟩
  · refine le_trans ?_ (le_trans hfail herr)
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ (p.run s).support
    · by_cases hG1 : Good₁ x.1
      · have hG2 : Good₂ x.1 := hG x.1 (x.2 - s) (hsupp x hx).2 hG1
        simp [Set.indicator_of_notMem (show x ∉ {x | ¬ Good₂ x.1} from not_not.2 hG2)]
      · rw [Set.indicator_of_mem (show x ∈ {x | ¬ Good₁ x.1} from hG1)]
        exact Set.indicator_le_self _ _ x
    · have h0 : (p.run s) x = 0 := by simpa [PMF.mem_support_iff] using hx
      simp [Set.indicator, h0]

private lemma ProbSpec_bind {α β : Type} {p : Prog α} {f : α → Prog β}
    {Good₁ : α → Prop} {Supp₁ : α → ℕ → Prop} {err₁ : ℝ≥0∞}
    {Good₂ : β → Prop} {Supp₂ : α → ℕ → β → ℕ → Prop} {err₂ : ℝ≥0∞}
    {Supp₃ : β → ℕ → Prop}
    (hp : ProbSpec p Good₁ Supp₁ err₁)
    (hf_supp : ∀ a c₁, Supp₁ a c₁ → ∀ s, ∀ y ∈ ((f a).run s).support, s ≤ y.2 ∧ Supp₂ a c₁ y.1 (y.2 - s))
    (hf_err : ∀ a c₁, Supp₁ a c₁ → Good₁ a → ∀ s, ((f a).run s).toOuterMeasure {y | ¬ Good₂ y.1} ≤ err₂)
    (hS : ∀ a c₁ b c₂, Supp₁ a c₁ → Supp₂ a c₁ b c₂ → Supp₃ b (c₁ + c₂)) :
    ProbSpec (p >>= f) Good₂ Supp₃ (err₁ + err₂) := by
  intro s
  rcases hp s with ⟨hsupp, hfail⟩
  constructor
  · intro y hy
    change y ∈ ((p.run s).bind fun x => (f x.1).run x.2).support at hy
    rw [PMF.mem_support_bind_iff] at hy
    rcases hy with ⟨x, hx, hyx⟩
    rcases hsupp x hx with ⟨hsx, hS1⟩
    rcases hf_supp x.1 (x.2 - s) hS1 x.2 y hyx with ⟨hxy, hS2⟩
    have hadd : (x.2 - s) + (y.2 - x.2) = y.2 - s := by omega
    exact ⟨le_trans hsx hxy, hadd ▸ hS x.1 (x.2 - s) y.1 (y.2 - x.2) hS1 hS2⟩
  · change ((p.run s).bind fun x => (f x.1).run x.2).toOuterMeasure {y | ¬ Good₂ y.1} ≤ err₁ + err₂
    rw [PMF.toOuterMeasure_bind_apply]
    have hpt : ∀ x, (p.run s) x * ((f x.1).run x.2).toOuterMeasure {y | ¬ Good₂ y.1} ≤
        ({x : α × ℕ | ¬ Good₁ x.1}.indicator (p.run s) x) + (p.run s) x * err₂ := by
      intro x
      by_cases hx : x ∈ (p.run s).support
      · by_cases hG1 : Good₁ x.1
        · have hle := hf_err x.1 (x.2 - s) (hsupp x hx).2 hG1 x.2
          exact le_trans (by gcongr) le_add_self
        · have hle1 := pmf_toOuterMeasure_le_one ((f x.1).run x.2) {y | ¬ Good₂ y.1}
          have h1 : (p.run s) x * ((f x.1).run x.2).toOuterMeasure {y | ¬ Good₂ y.1} ≤ (p.run s) x := by
            calc (p.run s) x * ((f x.1).run x.2).toOuterMeasure {y | ¬ Good₂ y.1}
                ≤ (p.run s) x * 1 := by gcongr
              _ = (p.run s) x := mul_one _
          rw [Set.indicator_of_mem (show x ∈ {x : α × ℕ | ¬ Good₁ x.1} from hG1)]
          exact le_trans h1 le_self_add
      · have h0 : (p.run s) x = 0 := by simpa [PMF.mem_support_iff] using hx
        simp [h0]
    calc ∑' x, (p.run s) x * ((f x.1).run x.2).toOuterMeasure {y | ¬ Good₂ y.1}
        ≤ ∑' x, (({x : α × ℕ | ¬ Good₁ x.1}.indicator (p.run s) x) + (p.run s) x * err₂) :=
          ENNReal.tsum_le_tsum hpt
      _ = (p.run s).toOuterMeasure {x | ¬ Good₁ x.1} + (∑' x, (p.run s) x) * err₂ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.toOuterMeasure_apply]
      _ = (p.run s).toOuterMeasure {x | ¬ Good₁ x.1} + err₂ := by
          rw [PMF.tsum_coe, one_mul]
      _ ≤ err₁ + err₂ := by gcongr

private lemma ProbSpec_bind0' {α β : Type} {p : Prog α} {f : α → Prog β}
    {Supp₁ : α → ℕ → Prop} {Good₂ : β → Prop} {Supp₂ : α → ℕ → β → ℕ → Prop} {err₂ : ℝ≥0∞}
    (hp : ProbSpec p (fun _ => True) Supp₁ 0)
    (hf : ∀ a c₁, Supp₁ a c₁ → ProbSpec (f a) Good₂ (Supp₂ a c₁) err₂) :
    ProbSpec (p >>= f) Good₂ (fun b c => ∃ a c₁ c₂, Supp₁ a c₁ ∧ Supp₂ a c₁ b c₂ ∧ c = c₁ + c₂) err₂ := by
  have h := ProbSpec_bind hp
    (Supp₃ := fun b c => ∃ a c₁ c₂, Supp₁ a c₁ ∧ Supp₂ a c₁ b c₂ ∧ c = c₁ + c₂)
    (fun a c₁ hS1 s => (hf a c₁ hS1 s).1)
    (fun a c₁ hS1 _ s => (hf a c₁ hS1 s).2)
    (fun a c₁ b c₂ h1 h2 => ⟨a, c₁, c₂, h1, h2, rfl⟩)
  simpa using h

private lemma ProbSpec_bind0 {α β : Type} {p : Prog α} {f : α → Prog β}
    {Supp₁ : α → ℕ → Prop} {Good₂ : β → Prop} {Supp₂ : α → ℕ → β → ℕ → Prop} {err₂ : ℝ≥0∞}
    {Supp₃ : β → ℕ → Prop}
    (hp : ProbSpec p (fun _ => True) Supp₁ 0)
    (hf : ∀ a c₁, Supp₁ a c₁ → ProbSpec (f a) Good₂ (Supp₂ a c₁) err₂)
    (hS : ∀ a c₁ b c₂, Supp₁ a c₁ → Supp₂ a c₁ b c₂ → Supp₃ b (c₁ + c₂)) :
    ProbSpec (p >>= f) Good₂ Supp₃ err₂ :=
  ProbSpec_weaken (ProbSpec_bind0' hp hf) (fun _ _ _ hG => hG)
    (fun b _ ⟨a, c₁, c₂, h1, h2, heq⟩ => heq ▸ hS a c₁ b c₂ h1 h2) le_rfl

private lemma ProbSpec_charge_bind {β : Type} {k : ℕ} {p : Prog β} {Good : β → Prop}
    {Supp₁ Supp₂ : β → ℕ → Prop} {err : ℝ≥0∞}
    (hp : ProbSpec p Good Supp₁ err) (hS : ∀ b c, Supp₁ b c → Supp₂ b (k + c)) :
    ProbSpec (charge k >>= fun _ => p) Good Supp₂ err :=
  ProbSpec_bind0 (ProbSpec_charge (k := k) (Supp := fun _ c => c = k) rfl)
    (Supp₂ := fun _ _ b c => Supp₁ b c) (fun _ _ _ => hp)
    (fun _ _ b c₂ hc₁ hS1 => hc₁ ▸ hS b c₂ hS1)

private lemma ProbSpec_opn_bind {α β : Type} {k : ℕ} {a : α} {f : α → Prog β}
    {Good : β → Prop} {Supp₁ Supp₂ : β → ℕ → Prop} {err : ℝ≥0∞}
    (hf : ProbSpec (f a) Good Supp₁ err) (hS : ∀ b c, Supp₁ b c → Supp₂ b (k + c)) :
    ProbSpec (opn k a >>= f) Good Supp₂ err :=
  ProbSpec_bind0 (ProbSpec_opn trivial (Supp := fun x c => x = a ∧ c = k) ⟨rfl, rfl⟩)
    (Supp₂ := fun _ _ b c => Supp₁ b c) (fun _ _ h => h.1 ▸ hf)
    (fun _ _ b c₂ h hS1 => h.2 ▸ hS b c₂ hS1)

private lemma ProbSpec_opn_add {α β : Type} {k : ℕ} {a : α} {f : α → Prog β}
    {Good : β → Prop} {A : β → Prop} {s0 B : ℝ} {err : ℝ≥0∞}
    (hf : ProbSpec (f a) Good (fun b c => A b ∧ s0 + (k : ℝ) + (c : ℝ) ≤ B) err) :
    ProbSpec (opn k a >>= f) Good (fun b c => A b ∧ s0 + (c : ℝ) ≤ B) err :=
  ProbSpec_opn_bind hf (fun b c ⟨hA, hc⟩ => ⟨hA, by push_cast; linarith only [hc]⟩)

private lemma ProbSpec_bind0_add {α β : Type} {p : Prog α} {f : α → Prog β}
    {a0 : α} {K : ℕ} {Good : β → Prop} {A : β → Prop} {s0 B : ℝ} {err : ℝ≥0∞}
    (hp : ProbSpec p (fun _ => True) (fun a c => a = a0 ∧ c ≤ K) 0)
    (hf : ProbSpec (f a0) Good (fun b c => A b ∧ s0 + (K : ℝ) + (c : ℝ) ≤ B) err) :
    ProbSpec (p >>= f) Good (fun b c => A b ∧ s0 + (c : ℝ) ≤ B) err :=
  ProbSpec_bind0 hp (Supp₂ := fun _ _ b c => A b ∧ s0 + (K : ℝ) + (c : ℝ) ≤ B)
    (fun _ _ ha => ha.1 ▸ hf)
    (fun _ c₁ b c₂ ⟨_, hc₁⟩ ⟨hA, hc₂⟩ =>
      ⟨hA, by have hc1R : (c₁ : ℝ) ≤ K := Nat.cast_le.2 hc₁; push_cast; linarith only [hc1R, hc₂]⟩)

private lemma ProbSpec_map_pure {α β : Type} {p : Prog α} {f : α → β}
    {Good : β → Prop} {Supp : α → ℕ → Prop} {Supp' : β → ℕ → Prop} {err : ℝ≥0∞}
    (hp : ProbSpec p (fun a => Good (f a)) Supp err)
    (hS : ∀ a c, Supp a c → Supp' (f a) c) :
    ProbSpec (p >>= fun a => pure (f a)) Good Supp' err := by
  have h := ProbSpec_bind hp
    (Good₂ := Good) (Supp₂ := fun a _ b c => b = f a ∧ c = 0) (err₂ := 0)
    (Supp₃ := Supp')
    (fun a _ _ => (ProbSpec_pure (a := f a) (Good := fun _ => True)
      (Supp := fun b c => b = f a ∧ c = 0) trivial ⟨rfl, rfl⟩ · |>.1))
    (fun a _ _ hG => (ProbSpec_pure (a := f a) (Good := Good)
      (Supp := fun _ _ => True) hG trivial · |>.2))
    (fun a c₁ b c₂ h1 ⟨hb, hc2⟩ => by rw [hb, hc2, add_zero]; exact hS a c₁ h1)
  simpa using h

private lemma ProbSpec_foldP_det {α β : Type} (l : List α) (f : β → α → Prog β)
    (g : β → α → β) (C : ℕ) (b : β)
    (hf : ∀ acc a, a ∈ l → ProbSpec (f acc a) (fun _ => True) (fun res c => res = g acc a ∧ c ≤ C) 0) :
    ProbSpec (foldP l f b) (fun _ => True) (fun res c => res = l.foldl g b ∧ c ≤ l.length * (1 + C)) 0 := by
  induction l generalizing b with
  | nil => exact ProbSpec_pure trivial ⟨rfl, by simp⟩
  | cons a t ih =>
      simp only [foldP]
      refine ProbSpec_charge_bind (ProbSpec_bind0' (hf b a List.mem_cons_self) fun b' _ _ =>
        ih b' (fun acc x hx => hf acc x (List.mem_cons_of_mem a hx))) ?_
      rintro res _ ⟨b', c₁, c₂, ⟨hb'eq, hc₁⟩, ⟨hres, hc₂⟩, rfl⟩
      refine ⟨by rw [hres, hb'eq]; rfl, ?_⟩
      simp only [List.length_cons]
      have : (t.length + 1) * (1 + C) = 1 + C + t.length * (1 + C) := by ring
      omega

private lemma prod_list_ge1 : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → 1 ≤ l.prod
  | [], _ => by simp
  | a :: t, h => by
      simp only [List.prod_cons]
      exact Nat.mul_pos (h a List.mem_cons_self) (prod_list_ge1 t fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma ProbSpec_foldProd {α β : Type} :
    ∀ (cs : List (List α)) (body : β → List α → Prog β)
      (Supp : β → Prop) (Inv : (List α → Prop) → β → Prop)
      (C_body : ℕ) (err_step : ℝ≥0∞),
      (∀ c ∈ cs, 1 ≤ c.length) →
      (∀ (Q : List α → Prop) (b' : β) (Vs : List α),
        List.Forall₂ (· ∈ ·) Vs cs → Supp b' →
        (∀ s, ∀ y ∈ ((body b' Vs).run s).support, s ≤ y.2 ∧ Supp y.1 ∧ y.2 - s ≤ C_body) ∧
        (Inv Q b' → ∀ s, ((body b' Vs).run s).toOuterMeasure {y | ¬ Inv (fun u => Q u ∨ u = Vs) y.1} ≤ err_step)) →
      (∀ b, Supp b → ∀ s, ∀ y ∈ ((foldProd cs body b).run s).support,
        s ≤ y.2 ∧ Supp y.1 ∧ y.2 - s ≤ (cs.map List.length).prod * (cs.length + C_body)) ∧
      (∀ (P : List α → Prop) (b : β), Supp b → Inv P b →
        ∀ s, ((foldProd cs body b).run s).toOuterMeasure
          {y | ¬ Inv (fun u => P u ∨ List.Forall₂ (· ∈ ·) u cs) y.1} ≤
          ((cs.map List.length).prod : ℕ) * err_step)
  | [], body, Supp, Inv, C_body, err_step, _, hbody => by
      simp only [foldProd, List.map_nil, List.prod_nil, List.length_nil, zero_add, one_mul, Nat.cast_one]
      refine ⟨fun b hSb s => (hbody (fun _ => False) b [] List.Forall₂.nil hSb).1 s,
              fun P b hSb hIb s => ?_⟩
      have heq : (fun (u : List α) => P u ∨ List.Forall₂ (· ∈ ·) u ([] : List (List α))) =
          (fun u => P u ∨ u = []) := by
        funext u; simp [List.forall₂_nil_right_iff]
      rw [heq]
      exact (hbody P b [] List.Forall₂.nil hSb).2 hIb s
  | c :: rest, body, Supp, Inv, C_body, err_step, hne, hbody => by
      simp only [foldProd]
      have hrest_ne : ∀ r ∈ rest, 1 ≤ r.length := fun r hr => hne r (List.mem_cons_of_mem c hr)
      have hprod_rest_ge1 : 1 ≤ (rest.map List.length).prod :=
        prod_list_ge1 _ fun x hx => by
          rcases List.mem_map.1 hx with ⟨r, hr, rfl⟩; exact hrest_ne r hr
      have hinner : ∀ a ∈ c,
          (∀ b, Supp b → ∀ s, ∀ y ∈ ((foldProd rest (fun b' r => body b' (a :: r)) b).run s).support,
            s ≤ y.2 ∧ Supp y.1 ∧ y.2 - s ≤ (rest.map List.length).prod * (rest.length + C_body)) ∧
          (∀ (P₀ : List α → Prop) (b : β), Supp b → Inv P₀ b →
            ∀ s, ((foldProd rest (fun b' r => body b' (a :: r)) b).run s).toOuterMeasure
              {y | ¬ Inv (fun u => P₀ u ∨ ∃ r, u = a :: r ∧ List.Forall₂ (· ∈ ·) r rest) y.1} ≤
              ((rest.map List.length).prod : ℕ) * err_step) := by
        intro a hac
        have hrec := ProbSpec_foldProd rest (fun b' r => body b' (a :: r)) Supp
          (fun Q b' => Inv (fun u => ∃ r, u = a :: r ∧ Q r) b')
          C_body err_step hrest_ne
          (fun Q b' r hr hSb' => by
            have hb := hbody (fun u => ∃ r', u = a :: r' ∧ Q r') b' (a :: r) (List.Forall₂.cons hac hr) hSb'
            refine ⟨hb.1, fun hIQ s => ?_⟩
            have heq : (fun u => (∃ r', u = a :: r' ∧ Q r') ∨ u = a :: r) =
                (fun u => ∃ r', u = a :: r' ∧ (Q r' ∨ r' = r)) := by
              funext u; apply propext
              constructor
              · rintro (⟨r', rfl, hq⟩ | rfl)
                · exact ⟨r', rfl, Or.inl hq⟩
                · exact ⟨r, rfl, Or.inr rfl⟩
              · rintro ⟨r', rfl, hq | rfl⟩
                · exact Or.inl ⟨r', rfl, hq⟩
                · exact Or.inr rfl
            rw [← heq]; exact hb.2 hIQ s)
        refine ⟨hrec.1, fun P₀ b hSb hIb s => ?_⟩
        have hrec2 := ProbSpec_foldProd rest (fun b' r => body b' (a :: r)) Supp
          (fun Q b' => Inv (fun u => P₀ u ∨ ∃ r, u = a :: r ∧ Q r) b')
          C_body err_step hrest_ne
          (fun Q b' r hr hSb' => by
            have hb := hbody (fun u => P₀ u ∨ ∃ r', u = a :: r' ∧ Q r') b' (a :: r)
              (List.Forall₂.cons hac hr) hSb'
            refine ⟨hb.1, fun hIQ s => ?_⟩
            have heq : (fun u => (P₀ u ∨ ∃ r', u = a :: r' ∧ Q r') ∨ u = a :: r) =
                (fun u => P₀ u ∨ ∃ r', u = a :: r' ∧ (Q r' ∨ r' = r)) := by
              funext u; apply propext
              constructor
              · rintro ((h | ⟨r', rfl, hq⟩) | rfl)
                · exact Or.inl h
                · exact Or.inr ⟨r', rfl, Or.inl hq⟩
                · exact Or.inr ⟨r, rfl, Or.inr rfl⟩
              · rintro (h | ⟨r', rfl, hq | rfl⟩)
                · exact Or.inl (Or.inl h)
                · exact Or.inl (Or.inr ⟨r', rfl, hq⟩)
                · exact Or.inr rfl
            rw [← heq]; exact hb.2 hIQ s)
        have h := hrec2.2 (fun _ => False) b hSb (by convert hIb using 1; funext u; simp) s
        have heq : (fun u => P₀ u ∨ ∃ r, u = a :: r ∧ (False ∨ List.Forall₂ (· ∈ ·) r rest)) =
            (fun u => P₀ u ∨ ∃ r, u = a :: r ∧ List.Forall₂ (· ∈ ·) r rest) := by
          funext u; simp
        rwa [heq] at h
      have hloop : ∀ (l : List α), (∀ a ∈ l, a ∈ c) →
          (∀ b, Supp b → ∀ s, ∀ y ∈ ((foldP l (fun acc a => foldProd rest (fun b' r => body b' (a :: r)) acc) b).run s).support,
            s ≤ y.2 ∧ Supp y.1 ∧ y.2 - s ≤ l.length * (1 + (rest.map List.length).prod * (rest.length + C_body))) ∧
          (∀ (P₀ : List α → Prop) (b : β), Supp b → Inv P₀ b →
            ∀ s, ((foldP l (fun acc a => foldProd rest (fun b' r => body b' (a :: r)) acc) b).run s).toOuterMeasure
              {y | ¬ Inv (fun u => P₀ u ∨ ∃ a ∈ l, ∃ r, u = a :: r ∧ List.Forall₂ (· ∈ ·) r rest) y.1} ≤
              ((l.length * (rest.map List.length).prod : ℕ) : ℝ≥0∞) * err_step) := by
        intro l
        induction l with
        | nil =>
            intro _
            refine ⟨fun b hSb s y hy => ?_, fun P₀ b hSb hIb s => ?_⟩
            · have hrun : (foldP ([] : List α) (fun acc a => foldProd rest (fun b' r => body b' (a :: r)) acc) b).run s =
                  PMF.pure (b, s) := rfl
              rw [hrun, PMF.support_pure, Set.mem_singleton_iff] at hy
              rw [hy]; exact ⟨le_rfl, hSb, by simp⟩
            · have h0 := (ProbSpec_pure (a := b)
                (Good := Inv fun u => P₀ u ∨ ∃ a ∈ ([] : List α), ∃ r, u = a :: r ∧ List.Forall₂ (· ∈ ·) r rest)
                (Supp := fun _ _ => True) (by convert hIb using 1; funext u; simp) trivial s).2
              simpa [foldP] using h0
        | cons a t iht =>
            intro hl
            have ha := hinner a (hl a List.mem_cons_self)
            have ht := iht (fun x hx => hl x (List.mem_cons_of_mem a hx))
            constructor
            · intro b hSb s y hy
              simp only [foldP] at hy
              have hps := ProbSpec_charge_bind (k := 1)
                (Supp₂ := fun res k => Supp res ∧ k ≤ (a :: t).length * (1 + (rest.map List.length).prod * (rest.length + C_body)))
                (ProbSpec_bind0'
                  (p := foldProd rest (fun b' r => body b' (a :: r)) b)
                  (Good₂ := fun _ => True)
                  (Supp₁ := fun b' k => Supp b' ∧ k ≤ (rest.map List.length).prod * (rest.length + C_body))
                  (Supp₂ := fun _ _ res k => Supp res ∧ k ≤ t.length * (1 + (rest.map List.length).prod * (rest.length + C_body)))
                  (fun s' => ⟨ha.1 b hSb s', le_of_eq (pmf_compl_zero_of_support _ _ fun _ _ => trivial)⟩)
                  (fun b' _ hb' s' => ⟨ht.1 b' hb'.1 s', le_of_eq (pmf_compl_zero_of_support _ _ fun _ _ => trivial)⟩))
                (fun res _ ⟨_, c₁, c₂, ⟨_, hc₁⟩, ⟨hSr, hc₂⟩, heq⟩ => by
                  refine ⟨hSr, ?_⟩
                  simp only [List.length_cons]
                  have : (t.length + 1) * (1 + (rest.map List.length).prod * (rest.length + C_body)) =
                      1 + (rest.map List.length).prod * (rest.length + C_body) +
                      t.length * (1 + (rest.map List.length).prod * (rest.length + C_body)) := by ring
                  omega)
              exact (hps s).1 y hy
            · intro P₀ b hSb hIb s
              simp only [foldP]
              set P₁ : List α → Prop := fun u => P₀ u ∨ ∃ r, u = a :: r ∧ List.Forall₂ (· ∈ ·) r rest
              have hps := ProbSpec_charge_bind (k := 1) (Supp₂ := fun res _ => Supp res) (ProbSpec_bind
                (p := foldProd rest (fun b' r => body b' (a :: r)) b)
                (Good₁ := Inv P₁)
                (Supp₁ := fun b' _ => Supp b')
                (err₁ := ((rest.map List.length).prod : ℕ) * err_step)
                (Good₂ := Inv fun u => P₁ u ∨ ∃ x ∈ t, ∃ r, u = x :: r ∧ List.Forall₂ (· ∈ ·) r rest)
                (Supp₂ := fun _ _ res _ => Supp res)
                (err₂ := ((t.length * (rest.map List.length).prod : ℕ) : ℝ≥0∞) * err_step)
                (Supp₃ := fun res _ => Supp res)
                (fun s' => ⟨fun y hy => ⟨(ha.1 b hSb s' y hy).1, (ha.1 b hSb s' y hy).2.1⟩, ha.2 P₀ b hSb hIb s'⟩)
                (fun b' _ hSb' s' y hy => ⟨(ht.1 b' hSb' s' y hy).1, (ht.1 b' hSb' s' y hy).2.1⟩)
                (fun b' _ hSb' hIb' s' => ht.2 P₁ b' hSb' hIb' s')
                (fun _ _ _ _ _ hS => hS))
                (fun _ _ hS => hS)
              have hle := (hps s).2
              have hPeq : (fun u => P₁ u ∨ ∃ x ∈ t, ∃ r, u = x :: r ∧ List.Forall₂ (· ∈ ·) r rest) =
                  (fun u => P₀ u ∨ ∃ x ∈ a :: t, ∃ r, u = x :: r ∧ List.Forall₂ (· ∈ ·) r rest) := by
                funext u; apply propext
                constructor
                · rintro ((h | ⟨r, rfl, hr⟩) | ⟨x, hx, r, rfl, hr⟩)
                  · exact Or.inl h
                  · exact Or.inr ⟨a, List.mem_cons_self, r, rfl, hr⟩
                  · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, r, rfl, hr⟩
                · rintro (h | ⟨x, hx, r, rfl, hr⟩)
                  · exact Or.inl (Or.inl h)
                  · rcases List.mem_cons.1 hx with rfl | hxt
                    · exact Or.inl (Or.inr ⟨r, rfl, hr⟩)
                    · exact Or.inr ⟨x, hxt, r, rfl, hr⟩
              rw [hPeq] at hle
              refine le_trans hle (le_of_eq ?_)
              rw [← add_mul]
              congr 1
              simp only [List.length_cons]
              push_cast
              ring
      have hlc := hloop c (fun _ h => h)
      refine ⟨fun b hSb s y hy => ?_, fun P b hSb hIb s => ?_⟩
      · rcases hlc.1 b hSb s y hy with ⟨hs, hSy, hcost⟩
        refine ⟨hs, hSy, le_trans hcost ?_⟩
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have h1 : 1 + (rest.map List.length).prod * (rest.length + C_body) ≤
            (rest.map List.length).prod * (rest.length + 1 + C_body) := by
          have : (rest.map List.length).prod * (rest.length + 1 + C_body) =
              (rest.map List.length).prod + (rest.map List.length).prod * (rest.length + C_body) := by ring
          omega
        calc c.length * (1 + (rest.map List.length).prod * (rest.length + C_body))
            ≤ c.length * ((rest.map List.length).prod * (rest.length + 1 + C_body)) :=
              Nat.mul_le_mul_left _ h1
          _ = c.length * (rest.map List.length).prod * (rest.length + 1 + C_body) := by ring
      · have h := hlc.2 P b hSb hIb s
        have hPeq : (fun u => P u ∨ ∃ a ∈ c, ∃ r, u = a :: r ∧ List.Forall₂ (· ∈ ·) r rest) =
            (fun u => P u ∨ List.Forall₂ (· ∈ ·) u (c :: rest)) := by
          funext u; apply propext
          constructor
          · rintro (h | ⟨a, ha, r, rfl, hr⟩)
            · exact Or.inl h
            · exact Or.inr (List.Forall₂.cons ha hr)
          · rintro (h | hfa)
            · exact Or.inl h
            · cases hfa with
              | cons ha hr => exact Or.inr ⟨_, ha, _, rfl, hr⟩
        rw [hPeq] at h
        simpa [List.map_cons, List.prod_cons] using h

/-! ### Part 2: Pure list, weight, order, swap, and revenue helpers -/

private lemma foldr_op_push {α : Type} (op : α → α → α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a) :
    ∀ (l : List α) (a b : α), op a (l.foldr op b) = l.foldr op (op a b)
  | [], _, _ => rfl
  | y :: s, a, b => by
      simp only [List.foldr_cons]
      rw [← hassoc, hcomm a y, hassoc, foldr_op_push op hassoc hcomm s a b]

private lemma foldl_eq_foldr_of_comm_assoc {α : Type} (op : α → α → α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a) :
    ∀ (l : List α) (a : α), l.foldl op a = l.foldr op a
  | [], _ => rfl
  | x :: t, a => by
      simp only [List.foldl_cons, List.foldr_cons]
      rw [foldl_eq_foldr_of_comm_assoc op hassoc hcomm t (op a x), hcomm a x,
          ← foldr_op_push op hassoc hcomm t x a]

private lemma foldr_max_ge_mem {α : Type} [LinearOrder α] :
    ∀ (l : List α) (a : α), a ≤ l.foldr max a ∧ ∀ x ∈ l, x ≤ l.foldr max a
  | [], _ => ⟨le_rfl, fun _ h => by simp at h⟩
  | y :: s, a => by
      have ih := foldr_max_ge_mem s a
      refine ⟨le_trans ih.1 (le_max_right _ _), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxs
      · exact le_max_left _ _
      · exact le_trans (ih.2 x hxs) (le_max_right _ _)

private lemma foldr_max_eq_or_mem {α : Type} [LinearOrder α] :
    ∀ (l : List α) (a : α), l.foldr max a = a ∨ l.foldr max a ∈ l
  | [], _ => Or.inl rfl
  | y :: s, a => by
      simp only [List.foldr_cons]
      rcases max_choice y (s.foldr max a) with h | h
      · rw [h]; exact Or.inr List.mem_cons_self
      · rw [h]
        rcases foldr_max_eq_or_mem s a with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem y h')

private lemma foldr_min_le_mem {α : Type} [LinearOrder α] :
    ∀ (l : List α) (a : α), l.foldr min a ≤ a ∧ ∀ x ∈ l, l.foldr min a ≤ x
  | [], _ => ⟨le_rfl, fun _ h => by simp at h⟩
  | y :: s, a => by
      have ih := foldr_min_le_mem s a
      refine ⟨le_trans (min_le_right _ _) ih.1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxs
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih.2 x hxs)

private lemma foldr_min_eq_or_mem {α : Type} [LinearOrder α] :
    ∀ (l : List α) (a : α), l.foldr min a = a ∨ l.foldr min a ∈ l
  | [], _ => Or.inl rfl
  | y :: s, a => by
      simp only [List.foldr_cons]
      rcases min_choice y (s.foldr min a) with h | h
      · rw [h]; exact Or.inr List.mem_cons_self
      · rw [h]
        rcases foldr_min_eq_or_mem s a with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem y h')

private lemma weights_bounds {n : ℕ} (hn : 1 ≤ n) (wts : Weights n) (hw : wts.Pos) :
    (∀ i, wts.w i ≤ wts.wmax) ∧ (∃ i, wts.w i = wts.wmax) ∧
    (∀ i, wts.wmin ≤ wts.w i) ∧ (∃ i, wts.w i = wts.wmin) ∧
    0 < wts.wmin ∧ 1 ≤ wts.Delta ∧ 0 ≤ Real.log wts.Delta := by
  have hmax_all : ∀ i, wts.w i ≤ wts.wmax := fun i =>
    (foldr_max_ge_mem ((List.finRange n).map wts.w) 0).2 (wts.w i)
      (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  have hmax_ex : ∃ i, wts.w i = wts.wmax := by
    rcases foldr_max_eq_or_mem ((List.finRange n).map wts.w) 0 with h0 | hmem
    · exfalso
      have i0 : Fin n := ⟨0, hn⟩
      have hle := hmax_all i0
      have hpos := hw.2 i0
      unfold Weights.wmax at hle; linarith
    · rcases List.mem_map.1 hmem with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
  have hmin_all : ∀ i, wts.wmin ≤ wts.w i := fun i =>
    (foldr_min_le_mem ((List.finRange n).map wts.w) wts.wmax).2 (wts.w i)
      (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  have hmin_ex : ∃ i, wts.w i = wts.wmin := by
    rcases foldr_min_eq_or_mem ((List.finRange n).map wts.w) wts.wmax with heq | hmem
    · rcases hmax_ex with ⟨i, hi⟩
      exact ⟨i, hi.trans heq.symm⟩
    · rcases List.mem_map.1 hmem with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
  rcases hmin_ex with ⟨imin, himin⟩
  have hwmin_pos : 0 < wts.wmin := himin ▸ hw.2 imin
  have hwmin_le_max : wts.wmin ≤ wts.wmax := himin ▸ hmax_all imin
  have hD_ge1 : 1 ≤ wts.Delta := (one_le_div hwmin_pos).2 hwmin_le_max
  exact ⟨hmax_all, hmax_ex, hmin_all, ⟨imin, himin⟩, hwmin_pos, hD_ge1, Real.log_nonneg hD_ge1⟩

private lemma foldl_update {α β : Type} [DecidableEq α] (f : α → β) :
    ∀ (l : List α) (g : α → β),
      l.foldl (fun acc i => Function.update acc i (f i)) g = fun i => if i ∈ l then f i else g i
  | [], g => by funext i; simp
  | a :: t, g => by
      simp only [List.foldl_cons]
      rw [foldl_update f t (Function.update g a (f a))]
      funext i
      by_cases hit : i ∈ t
      · simp [hit]
      · by_cases hia : i = a
        · subst hia; simp [hit]
        · simp [hit, hia]

private lemma foldl_mul_len {α : Type} :
    ∀ (l : List (List α)) (m : ℕ), l.foldl (fun acc F => acc * F.length) m = m * (l.map List.length).prod
  | [], m => by simp
  | F :: t, m => by
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [foldl_mul_len t (m * F.length), mul_assoc]

private lemma foldl_filter_nonempty {α β : Type} [DecidableEq (List β)] (f : α → List β) :
    ∀ (l : List α) (init : List (List β)),
      l.foldl (fun acc k => if f k = [] then acc else acc ++ [f k]) init =
        init ++ (l.map f).filter (· ≠ [])
  | [], init => by simp
  | k :: t, init => by
      simp only [List.foldl_cons, List.map_cons, List.filter_cons]
      by_cases h : f k = []
      · simp [h, foldl_filter_nonempty f t init]
      · simp [h, foldl_filter_nonempty f t (init ++ [f k])]

private lemma mem_le_prod_list :
    ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → ∀ x ∈ l, x ≤ l.prod
  | [], _, _, h => by simp at h
  | a :: t, hge, x, hx => by
      simp only [List.prod_cons]
      have ha : 1 ≤ a := hge a List.mem_cons_self
      have ht : ∀ y ∈ t, 1 ≤ y := fun y hy => hge y (List.mem_cons_of_mem a hy)
      have htp : 1 ≤ t.prod := prod_list_ge1 t ht
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact Nat.le_mul_of_pos_right _ htp
      · exact le_trans (mem_le_prod_list t ht x hxt) (Nat.le_mul_of_pos_left _ ha)

private lemma classOrder_props {n : ℕ} (r : Fin n → ℝ) (kcl : Fin n → ℕ) (k : ℕ) :
    (∀ i, i ∈ classOrder r kcl k ↔ kcl i = k) ∧
    IsPriceOrder r (classOrder r kcl k).toFinset (classOrder r kcl k) := by
  set le : Fin n → Fin n → Bool := fun i j => decide (r j < r i ∨ (r j = r i ∧ i ≤ j))
  have hperm : (classOrder r kcl k).Perm ((List.finRange n).filter fun i => kcl i = k) :=
    List.mergeSort_perm _ _
  have hmem : ∀ i, i ∈ classOrder r kcl k ↔ kcl i = k := fun i => by
    rw [hperm.mem_iff, List.mem_filter]
    simp
  have hnodup : (classOrder r kcl k).Nodup :=
    hperm.nodup_iff.2 ((List.nodup_finRange n).filter _)
  have htrans : ∀ a b c : Fin n, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, le_trans h1' h2'⟩
  have htotal : ∀ a b : Fin n, le a b = true ∨ le b a = true := by
    intro a b
    simp only [le, decide_eq_true_eq]
    rcases lt_trichotomy (r b) (r a) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)
  have hpair_le : (classOrder r kcl k).Pairwise (fun i j => le i j = true) :=
    List.pairwise_mergeSort (le := le) htrans (fun a b => by simp [Bool.or_eq_true, htotal a b]) _
  have hpair : (classOrder r kcl k).Pairwise (fun i j => r j ≤ r i) :=
    hpair_le.imp fun {i j} h => by
      simp only [le, decide_eq_true_eq] at h
      rcases h with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
  exact ⟨hmem, hnodup, fun i => (List.mem_toFinset).symm, hpair⟩

private lemma foldl_swap_indep {n : ℕ} :
    ∀ (l : List (Finset (Fin n) × (Fin n → ℕ))) (U₁ U₂ : Fin n → ℕ) (i : Fin n),
      (∃ p ∈ l, i ∈ p.1) →
      (l.foldl (fun U p => swap p.1 U p.2) U₁) i = (l.foldl (fun U p => swap p.1 U p.2) U₂) i
  | [], _, _, _, ⟨_, hp, _⟩ => by simp at hp
  | p :: t, U₁, U₂, i, hex => by
      simp only [List.foldl_cons]
      by_cases ht : ∃ q ∈ t, i ∈ q.1
      · exact foldl_swap_indep t _ _ i ht
      · have hp : i ∈ p.1 := by
          rcases hex with ⟨q, hq, hiq⟩
          rcases List.mem_cons.1 hq with rfl | hqt
          · exact hiq
          · exact absurd ⟨q, hqt, hiq⟩ ht
        have hkeep : ∀ (s : List (Finset (Fin n) × (Fin n → ℕ))) (U : Fin n → ℕ),
            (∀ q ∈ s, i ∉ q.1) → (s.foldl (fun U q => swap q.1 U q.2) U) i = U i := by
          intro s
          induction s with
          | nil => intro U _; rfl
          | cons q r ih =>
              intro U hnot
              simp only [List.foldl_cons]
              rw [ih _ (fun x hx => hnot x (List.mem_cons_of_mem q hx))]
              simp [swap, hnot q List.mem_cons_self]
        push Not at ht
        rw [hkeep t _ ht, hkeep t _ ht]
        simp [swap, hp]

private lemma expXm_zero_eq_zero {n : ℕ} (wts : Weights n) (m : ℕ) (i : Fin n) :
    expXm wts 0 m i = 0 := by
  have hle : ∀ (k : ℕ) (x : (Fin n → ℕ) × ℕ), x ∈ (demand wts 0 k).support → x.1 i = 0 := by
    intro k
    induction k with
    | zero =>
        intro x hx; simp [demand] at hx; rw [hx]; rfl
    | succ k ih =>
        intro x hx
        rw [demand, PMF.mem_support_bind_iff] at hx
        rcases hx with ⟨y, hy, hstep⟩
        rw [PMF.mem_support_map_iff] at hstep
        rcases hstep with ⟨o, ho, rfl⟩
        have hy0 := ih y hy
        cases o with
        | none => exact hy0
        | some j =>
          exfalso
          have hzero : (0 - y.1 : Fin n → ℕ) j = 0 := by simp
          rw [step] at ho
          split_ifs at ho with hsum
          · simp [stepMass] at ho
          · simp at ho
  unfold expXm
  have h0 : (∑' x, demand wts 0 m x * ((x.1 i : ℕ) : ℝ≥0∞)) = 0 := by
    refine ENNReal.tsum_eq_zero.2 fun x => ?_
    by_cases hx : x ∈ (demand wts 0 m).support
    · simp [hle m x hx]
    · have : demand wts 0 m x = 0 := by simpa [PMF.mem_support_iff] using hx
      simp [this]
  rw [h0]; simp

private lemma expR_zero {n : ℕ} (wts : Weights n) (r : Fin n → ℝ) (pM : ℕ →₀ ℝ) :
    expR wts r pM 0 = 0 := by
  unfold expR expX
  simp [expXm_zero_eq_zero]

private lemma expR_nonneg {n : ℕ} (wts : Weights n) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (pM : ℕ →₀ ℝ) (hM : IsLaw pM) (U : Fin n → ℕ) : 0 ≤ expR wts r pM U := by
  unfold expR expX
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hr i)
    (Finset.sum_nonneg fun m _ => mul_nonneg (hM.1 m) ENNReal.toReal_nonneg)

private lemma opt_nonneg {n : ℕ} (I : Inst n) (_hI : I.Valid) : 0 ≤ opt I := by
  have hle : expR I.wts I.r I.pM 0 ≤ opt I :=
    Finset.le_sup' (expR I.wts I.r I.pM) (zero_mem_feasSet n I.C)
  rwa [expR_zero] at hle

private lemma supportSize_le_LM (pM : ℕ →₀ ℝ) (hM : IsLaw pM) :
    1 ≤ supportSize pM ∧ (supportSize pM : ℝ) ≤ LM pM ∧ 1 ≤ LM pM := by
  have hne : pM.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum := hM.2
    rw [Finsupp.sum, hemp, Finset.sum_empty] at hsum
    norm_num at hsum
  have h1 : 1 ≤ supportSize pM := Finset.card_pos.2 hne
  have h2 : (supportSize pM : ℝ) ≤ LM pM := by
    unfold supportSize LM
    have hcard : (pM.support.card : ℝ) = ∑ _m ∈ pM.support, (1 : ℝ) := by simp
    rw [hcard]
    exact Finset.sum_le_sum fun m _ => le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h1R : (1 : ℝ) ≤ supportSize pM := by exact_mod_cast h1
  exact ⟨h1, h2, le_trans h1R h2⟩

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at this

private lemma half_mul_le_log_one_add (e : ℝ) (he0 : 0 < e) (he1 : e ≤ 1) :
    e / 2 ≤ Real.log (1 + e) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + e)
  have h2 : e / 2 ≤ 1 - (1 + e)⁻¹ := by
    have hpos : 0 < 1 + e := by linarith
    rw [show 1 - (1 + e)⁻¹ = e / (1 + e) by field_simp; ring]
    exact div_le_div_of_nonneg_left (le_of_lt he0) hpos (by linarith)
  exact le_trans h2 h1

private lemma exp_le_rpow_of_ge2 {M : ℕ} (hM : 2 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t ≤ (M : ℝ) ^ (2 * t) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlogM : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) :=
    le_trans half_le_log_two (Real.log_le_log (by norm_num) (by exact_mod_cast hM))
  rw [Real.rpow_def_of_pos hMpos]
  apply Real.exp_le_exp.2
  nlinarith

private lemma ProbSpec_foldP_ords {n : ℕ} (r : Fin n → ℝ) (kcl : Fin n → ℕ) :
    ∀ (l : List ℕ) (acc : List (List (Fin n))),
      ProbSpec
        (foldP l (fun acc k => do
          let o ← opn (2 * (n + 1) * (n + 1)) (classOrder r kcl k)
          opn (acc.length + 2) (if o = [] then acc else acc ++ [o])) acc)
        (fun _ => True)
        (fun res c => res = acc ++ (l.map (classOrder r kcl)).filter (· ≠ []) ∧
          c ≤ l.length * (1 + 2 * (n + 1) * (n + 1) + (acc.length + l.length + 2)))
        0
  | [], acc => ProbSpec_pure trivial ⟨by simp, by simp⟩
  | k :: t, acc => by
      simp only [foldP]
      set o := classOrder r kcl k
      set acc₁ := if o = [] then acc else acc ++ [o]
      have hlen1 : acc₁.length ≤ acc.length + 1 := by
        dsimp [acc₁]; split_ifs <;> simp
      have hstep : ProbSpec
          (do let o ← opn (2 * (n + 1) * (n + 1)) (classOrder r kcl k)
              opn (acc.length + 2) (if o = [] then acc else acc ++ [o]))
          (fun _ => True)
          (fun b' c => b' = acc₁ ∧ c = 2 * (n + 1) * (n + 1) + (acc.length + 2)) 0 :=
        ProbSpec_opn_bind (Supp₁ := fun b' c => b' = acc₁ ∧ c = acc.length + 2)
          (ProbSpec_opn trivial ⟨rfl, rfl⟩)
          (fun b' c ⟨h1, h2⟩ => ⟨h1, by omega⟩)
      refine ProbSpec_charge_bind
        (Supp₂ := fun res c => res = acc ++ ((k :: t).map (classOrder r kcl)).filter (· ≠ []) ∧
          c ≤ (k :: t).length * (1 + 2 * (n + 1) * (n + 1) + (acc.length + (k :: t).length + 2)))
        (ProbSpec_bind0' hstep
          (Supp₂ := fun _ _ res c => res = acc₁ ++ (t.map (classOrder r kcl)).filter (· ≠ []) ∧
            c ≤ t.length * (1 + 2 * (n + 1) * (n + 1) + (acc₁.length + t.length + 2)))
          fun b' _ hb' => hb'.1 ▸ ProbSpec_foldP_ords r kcl t acc₁) ?_
      rintro res _ ⟨b', c₁, c₂, ⟨_, hc₁⟩, ⟨hres, hc₂⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hres]
        simp only [List.map_cons, List.filter_cons, acc₁, o]
        by_cases ho : classOrder r kcl k = []
        · simp [ho]
        · simp [ho]
      · simp only [List.length_cons] at hc₂ ⊢
        have hstep_le : t.length * (1 + 2 * (n + 1) * (n + 1) + (acc₁.length + t.length + 2)) ≤
            t.length * (1 + 2 * (n + 1) * (n + 1) + (acc.length + (t.length + 1) + 2)) :=
          Nat.mul_le_mul_left _ (by omega)
        have h1 : (t.length + 1) * (1 + 2 * (n + 1) * (n + 1) + (acc.length + (t.length + 1) + 2)) =
            (1 + 2 * (n + 1) * (n + 1) + (acc.length + (t.length + 1) + 2)) +
            t.length * (1 + 2 * (n + 1) * (n + 1) + (acc.length + (t.length + 1) + 2)) := by ring
        omega

private lemma ProbSpec_foldP_fams {n : ℕ} (I : Inst n) (wts' : Weights n) (e c₁_3 c₂_3 : ℝ)
    (he : 0 < e) (hc1 : 0 < c₁_3)
    (hfam : ∀ o, IsPriceOrder I.r o.toFinset o → wts'.UniformOn o.toFinset →
      ∀ x ∈ ((family I.r o I.C e).run 0).support,
        (x.1.length : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
        (x.2 : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
        IsUniversal wts' I.r I.pM I.C e o.toFinset x.1) :
    ∀ (ords : List (List (Fin n))) (acc : List (List (Fin n → ℕ))),
      (∀ o ∈ ords, IsPriceOrder I.r o.toFinset o ∧ wts'.UniformOn o.toFinset) →
      ProbSpec
        (foldP ords (fun acc o => do
          let F ← family I.r o I.C e
          opn (acc.length + 1) (acc ++ [F])) acc)
        (fun _ => True)
        (fun res c =>
          ∃ suf : List (List (Fin n → ℕ)), res = acc ++ suf ∧
            List.Forall₂ (fun o F =>
              (F.length : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
              IsUniversal wts' I.r I.pM I.C e o.toFinset F) ords suf ∧
            (c : ℝ) ≤ (ords.length : ℝ) *
              (1 + c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) + ((acc.length + ords.length + 1 : ℕ) : ℝ)))
        0
  | [], acc, _ => ProbSpec_pure trivial ⟨[], by simp, List.Forall₂.nil, by simp⟩
  | o :: t, acc, hords => by
      simp only [foldP]
      have ho := hords o List.mem_cons_self
      have hfam_o : ProbSpec (family I.r o I.C e) (fun _ => True)
          (fun F c => (F.length : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
            (c : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
            IsUniversal wts' I.r I.pM I.C e o.toFinset F) 0 :=
        ProbSpec_of_ShiftEquiv (ShiftEquiv_family I.r o I.C e)
          (fun x hx => hfam o ho.1 ho.2 x hx)
          (le_of_eq (pmf_compl_zero_of_support _ _ fun _ _ => trivial))
      have hstep : ProbSpec (do let F ← family I.r o I.C e; opn (acc.length + 1) (acc ++ [F]))
          (fun _ => True)
          (fun acc₁ c => ∃ F, acc₁ = acc ++ [F] ∧
            (F.length : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
            IsUniversal wts' I.r I.pM I.C e o.toFinset F ∧
            (c : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) + ((acc.length + 1 : ℕ) : ℝ)) 0 := by
        refine ProbSpec_bind0 hfam_o (fun F _ _ => ProbSpec_opn trivial
          (Supp := fun acc₁ c => acc₁ = acc ++ [F] ∧ c = acc.length + 1) ⟨rfl, rfl⟩) ?_
        intro F c₁ acc₁ c₂ ⟨hFl, hc₁, hFu⟩ ⟨hacc₁, hc₂⟩
        refine ⟨F, hacc₁, hFl, hFu, ?_⟩
        rw [Nat.cast_add, hc₂]; linarith
      refine ProbSpec_charge_bind (ProbSpec_bind0' hstep
        (Supp₂ := fun acc₁ _ res c => ∃ suf : List (List (Fin n → ℕ)), res = acc₁ ++ suf ∧
          List.Forall₂ (fun o F =>
            (F.length : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
            IsUniversal wts' I.r I.pM I.C e o.toFinset F) t suf ∧
          (c : ℝ) ≤ (t.length : ℝ) *
            (1 + c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) + ((acc₁.length + t.length + 1 : ℕ) : ℝ)))
        fun acc₁ _ h1 => by
        rcases h1 with ⟨F, rfl, _, _, _⟩
        exact ProbSpec_foldP_fams I wts' e c₁_3 c₂_3 he hc1 hfam t (acc ++ [F])
          (fun x hx => hords x (List.mem_cons_of_mem o hx))) ?_
      rintro res _ ⟨acc₁, c₁, c₂, ⟨F, rfl, hFl, hFu, hc₁⟩, ⟨suf, rfl, hfa, hc₂⟩, rfl⟩
      refine ⟨F :: suf, by simp, List.Forall₂.cons ⟨hFl, hFu⟩ hfa, ?_⟩
      have hlen_acc : (acc ++ [F]).length + t.length + 1 = acc.length + (o :: t).length + 1 := by
        simp; omega
      rw [hlen_acc] at hc₂
      have hlen_le : ((acc.length + 1 : ℕ) : ℝ) ≤ ((acc.length + (o :: t).length + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by simp : acc.length + 1 ≤ acc.length + (o :: t).length + 1)
      have hB_nn : 0 ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) := by positivity
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hcons : ((o :: t).length : ℝ) = (t.length : ℝ) + 1 := by simp
      rw [hcons]
      linarith only [hc₁, hc₂, hlen_le, hB_nn]

private lemma branch4_cost_bound
    (n C K K' N : ℕ) (ε δ Delta LM_val c_est c₁_3 c₂_3 A C1 C2 : ℝ)
    (hn : 1 ≤ n) (hC : 1 ≤ C) (hM2 : 2 ≤ n * C) (hK_ge1 : 1 ≤ K) (_hK'_ge1 : 1 ≤ K')
    (hK'_le : K' ≤ K) (hN_ge1 : 1 ≤ N)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hD1 : 1 ≤ Delta) (hLM1 : 1 ≤ LM_val)
    (hc_est : 0 < c_est) (_hc1_3 : 0 < c₁_3) (_hc2_3 : 0 < c₂_3) (hA : 0 < A)
    (hC1_ge : 200000 * c_est + 1000 ≤ C1) (hC2_eq : C2 = 600 * A + 300)
    (hK_le : (K : ℝ) ≤ 2 * (1 + Real.log Delta) / (ε / 5))
    (hF_le : c₁_3 * ((n * C : ℕ) : ℝ) ^ (c₂_3 / (ε / 5) ^ 2) ≤ ((n * C : ℕ) : ℝ) ^ (A / (ε / 5) ^ 2))
    (hN_le : (N : ℝ) ≤ ((n * C : ℕ) : ℝ) ^ (250 * A * ((1 + Real.log Delta) / ε ^ 3))) :
    let e := ε / 5
    let ε₀ := e / (1 + e)
    let M := n * C
    let C_setup : ℕ :=
      1 + 2 + 1 + n * 3 + n * 3 + 4 + n * 9 + n * (1 + (K + 3)) + n * 3 +
      (K + 1) * (1 + 2 * (n + 1) * (n + 1) + (K + 1 + 2))
    (C_setup : ℝ) +
      (K' : ℝ) * (1 + c₁_3 * ((M : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) + ((K' + 1 : ℕ) : ℝ)) +
      ((K' * (1 + (N + 2)) + 1 : ℕ) : ℝ) +
      (N : ℝ) * ((K' : ℝ) + ((2 * (n + 1) * (K' + 1) + (2 * n + 2) + 2 : ℕ) : ℝ) +
        c_est * (LM_val * (3 * (M : ℝ))) *
          (1 + ((2 * (M : ℝ)) * Delta / (ε₀ * e)) ^ 2) * (3 * (N : ℝ) * δ⁻¹)) ≤
      C1 * δ⁻¹ * LM_val * ((M : ℕ) : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
  intro e ε₀ M
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMge1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have he_pos : 0 < e := by positivity
  have he_lt : e < 1 / 5 := by dsimp [e]; linarith only [hε1]
  have hε₀_pos : 0 < ε₀ := div_pos he_pos (by linarith only [he_pos])
  have hδinv_gt1 : 1 < δ⁻¹ := (one_lt_inv₀ hδ0).2 hδ1
  have hlogD_nn : 0 ≤ Real.log Delta := Real.log_nonneg hD1
  set E : ℝ := (1 + Real.log Delta) / ε ^ 3
  have hε2_le : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
  have hε3_le2 : ε ^ 3 ≤ ε ^ 2 := by nlinarith only [hε0, hε1, hε2_le]
  have hε3_le1 : ε ^ 3 ≤ 1 := by linarith only [hε1, hε2_le, hε3_le2]
  have hE_ge1 : 1 ≤ E := by
    dsimp [E]; rw [one_le_div (pow_pos hε0 3)]
    linarith only [hε3_le1, hlogD_nn]
  have hMpow_mono : ∀ {a b : ℝ}, a ≤ b → (M : ℝ) ^ a ≤ (M : ℝ) ^ b :=
    fun h => Real.rpow_le_rpow_of_exponent_le hMge1 h
  have h_inv_ε_le_E : 1 / ε ≤ E := by
    dsimp [E]
    rw [div_le_div_iff₀ hε0 (pow_pos hε0 3)]
    nlinarith only [hε3_le2, hε2_le, hε0, hlogD_nn]
  have hK1_le : (K : ℝ) + 1 ≤ 11 * E := by
    have h1 : 2 * (1 + Real.log Delta) / e = 10 * ((1 + Real.log Delta) / ε) := by dsimp [e]; ring
    have h2 : (1 + Real.log Delta) / ε ≤ E := by
      dsimp [E]; rw [div_le_div_iff₀ hε0 (pow_pos hε0 3)]
      nlinarith only [hε3_le2, hε2_le, hε0, hlogD_nn]
    have hK_le' : (K : ℝ) ≤ 2 * (1 + Real.log Delta) / e := hK_le
    have hK' : (K : ℝ) ≤ 10 * ((1 + Real.log Delta) / ε) := by linarith only [hK_le', h1]
    linarith only [hK', h2, hE_ge1]
  have hK1_sq_le : ((K : ℝ) + 1) ^ 2 ≤ (M : ℝ) ^ (44 * E) := by
    calc ((K : ℝ) + 1) ^ 2 ≤ (11 * E) ^ 2 := by gcongr
      _ ≤ (Real.exp (11 * E)) ^ 2 := by gcongr; linarith only [Real.add_one_le_exp (11 * E)]
      _ = Real.exp (22 * E) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (M : ℝ) ^ (44 * E) := by
          have h := exp_le_rpow_of_ge2 (M := M) hM2 (show 0 ≤ 22 * E by positivity)
          convert h using 2; ring
  have hA_exp : A / e ^ 2 ≤ 250 * A * E := by
    have h1 : A / e ^ 2 = 25 * A * (1 / ε ^ 2) := by dsimp [e]; ring
    rw [h1]
    have h2 : 1 / ε ^ 2 ≤ E := by
      dsimp [E]; rw [div_le_div_iff₀ (pow_pos hε0 2) (pow_pos hε0 3)]
      nlinarith only [hε3_le2, hε0, hlogD_nn]
    have h3 : 25 * A * (1 / ε ^ 2) ≤ 25 * A * E := by gcongr
    nlinarith only [h3, hA, hE_ge1]
  have hF_le_big : c₁_3 * (M : ℝ) ^ (c₂_3 / e ^ 2) ≤ (M : ℝ) ^ (250 * A * E) :=
    le_trans hF_le (hMpow_mono hA_exp)
  have hD_sq_le : Delta ^ 2 ≤ (M : ℝ) ^ (4 * E) := by
    have h1 : Delta ^ 2 = Real.exp (2 * Real.log Delta) := by
      rw [show (2 : ℝ) * Real.log Delta = ((2 : ℕ) : ℝ) * Real.log Delta by norm_num,
          Real.exp_nat_mul, Real.exp_log (by linarith only [hD1])]
    rw [h1]
    have h2 : Real.exp (2 * Real.log Delta) ≤ (M : ℝ) ^ (4 * Real.log Delta) := by
      have h := exp_le_rpow_of_ge2 (M := M) hM2 (by positivity : 0 ≤ 2 * Real.log Delta)
      convert h using 2; ring
    refine le_trans h2 (hMpow_mono ?_)
    have h3 : Real.log Delta ≤ E := by
      dsimp [E]; rw [le_div_iff₀ (pow_pos hε0 3)]
      nlinarith only [hε3_le1, hlogD_nn]
    linarith only [h3]
  have h_inv_ε4 : (1 / ε) ^ 4 ≤ (M : ℝ) ^ (8 * E) := by
    calc (1 / ε) ^ 4 ≤ (Real.exp (1 / ε)) ^ 4 := by gcongr; linarith only [Real.add_one_le_exp (1 / ε)]
      _ = Real.exp (4 * (1 / ε)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (M : ℝ) ^ (8 * (1 / ε)) := by
          have h := exp_le_rpow_of_ge2 (M := M) hM2 (by positivity : 0 ≤ 4 * (1 / ε))
          convert h using 2; ring
      _ ≤ (M : ℝ) ^ (8 * E) := hMpow_mono (by linarith only [h_inv_ε_le_E])
  have hM3 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ (3 * E) := by
    rw [← Real.rpow_natCast]; exact hMpow_mono (by norm_num; linarith only [hE_ge1])
  have hM2_r : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ (2 * E) := by
    rw [← Real.rpow_natCast]; exact hMpow_mono (by norm_num; linarith only [hE_ge1])
  -- Bound the oracle term `N * C_est_R`
  have h_oracle :
      (N : ℝ) * (c_est * (LM_val * (3 * (M : ℝ))) *
        (1 + ((2 * (M : ℝ)) * Delta / (ε₀ * e)) ^ 2) * (3 * (N : ℝ) * δ⁻¹)) ≤
      180000 * c_est * δ⁻¹ * LM_val * (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
    have hε0e : 1 / (ε₀ * e) ≤ 50 / ε ^ 2 := by
      have h1 : 1 / (ε₀ * e) = (1 + e) / e ^ 2 := by dsimp [ε₀]; field_simp
      rw [h1]
      have h2 : (1 + e) / e ^ 2 ≤ 2 / e ^ 2 := div_le_div_of_nonneg_right (by linarith only [he_lt]) (by positivity)
      have h3 : 2 / e ^ 2 = 50 / ε ^ 2 := by dsimp [e]; ring
      linarith only [h2, h3]
    have hratio : (2 * (M : ℝ)) * Delta / (ε₀ * e) ≤ 100 * (M : ℝ) * Delta * (1 / ε) ^ 2 := by
      calc (2 * (M : ℝ)) * Delta / (ε₀ * e)
          = (2 * (M : ℝ) * Delta) * (1 / (ε₀ * e)) := by ring
        _ ≤ (2 * (M : ℝ) * Delta) * (50 / ε ^ 2) := by gcongr
        _ = 100 * (M : ℝ) * Delta * (1 / ε) ^ 2 := by ring
    have h1ge : 1 ≤ (100 * (M : ℝ) * Delta * (1 / ε) ^ 2) ^ 2 := by
      have h1e : 1 ≤ 1 / ε := (one_le_div hε0).2 (le_of_lt hε1)
      have hsq : 1 ≤ (1 / ε) ^ 2 := one_le_pow₀ h1e
      have hMD : 1 ≤ (M : ℝ) * Delta := by nlinarith only [hMge1, hD1]
      have hbase : 1 ≤ 100 * (M : ℝ) * Delta * (1 / ε) ^ 2 := by nlinarith only [hMD, hsq]
      nlinarith only [hbase]
    have hbrack : 1 + ((2 * (M : ℝ)) * Delta / (ε₀ * e)) ^ 2 ≤
        20000 * (M : ℝ) ^ 2 * Delta ^ 2 * (1 / ε) ^ 4 := by
      have hsq : ((2 * (M : ℝ)) * Delta / (ε₀ * e)) ^ 2 ≤
          (100 * (M : ℝ) * Delta * (1 / ε) ^ 2) ^ 2 := by gcongr
      calc 1 + ((2 * (M : ℝ)) * Delta / (ε₀ * e)) ^ 2
          ≤ 2 * (100 * (M : ℝ) * Delta * (1 / ε) ^ 2) ^ 2 := by linarith only [h1ge, hsq]
        _ = 20000 * (M : ℝ) ^ 2 * Delta ^ 2 * (1 / ε) ^ 4 := by ring
    have hprod_pows : (N : ℝ) ^ 2 * (M : ℝ) ^ 3 * Delta ^ 2 * (1 / ε) ^ 4 ≤
        (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
      have hN2 : (N : ℝ) ^ 2 ≤ (M : ℝ) ^ (500 * A * E) := by
        calc (N : ℝ) ^ 2 ≤ ((M : ℝ) ^ (250 * A * E)) ^ 2 := by gcongr
          _ = (M : ℝ) ^ (250 * A * E * 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_cast
          _ = (M : ℝ) ^ (500 * A * E) := by ring_nf
      calc (N : ℝ) ^ 2 * (M : ℝ) ^ 3 * Delta ^ 2 * (1 / ε) ^ 4
          ≤ (M : ℝ) ^ (500 * A * E) * (M : ℝ) ^ (3 * E) * (M : ℝ) ^ (4 * E) * (M : ℝ) ^ (8 * E) := by
            gcongr
        _ = (M : ℝ) ^ ((500 * A + 15) * E) := by
            simp only [← Real.rpow_add hMpos]; congr 1; ring
        _ ≤ (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
            refine hMpow_mono ?_
            rw [show C2 * (1 + Real.log Delta) / ε ^ 3 = C2 * E by dsimp [E]; ring, hC2_eq]
            nlinarith only [hA, hE_ge1]
    calc (N : ℝ) * (c_est * (LM_val * (3 * (M : ℝ))) *
            (1 + ((2 * (M : ℝ)) * Delta / (ε₀ * e)) ^ 2) * (3 * (N : ℝ) * δ⁻¹))
        ≤ (N : ℝ) * (c_est * (LM_val * (3 * (M : ℝ))) *
            (20000 * (M : ℝ) ^ 2 * Delta ^ 2 * (1 / ε) ^ 4) * (3 * (N : ℝ) * δ⁻¹)) := by
          gcongr
      _ = 180000 * c_est * δ⁻¹ * LM_val * ((N : ℝ) ^ 2 * (M : ℝ) ^ 3 * Delta ^ 2 * (1 / ε) ^ 4) := by
          ring
      _ ≤ 180000 * c_est * δ⁻¹ * LM_val * (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
          gcongr
  intro C_setup
  -- Bound all non-oracle terms!
  have h_non_oracle :
      (C_setup : ℝ) +
        (K' : ℝ) * (1 + c₁_3 * ((M : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) + ((K' + 1 : ℕ) : ℝ)) +
        ((K' * (1 + (N + 2)) + 1 : ℕ) : ℝ) +
        (N : ℝ) * ((K' : ℝ) + ((2 * (n + 1) * (K' + 1) + (2 * n + 2) + 2 : ℕ) : ℝ)) ≤
      1000 * δ⁻¹ * LM_val * (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
    have hnM : (n : ℝ) ≤ M := by exact_mod_cast Nat.le_mul_of_pos_right n hC
    have hnnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hK'R : (K' : ℝ) ≤ K := by exact_mod_cast hK'_le
    have hK'nn : (0 : ℝ) ≤ K' := Nat.cast_nonneg _
    have hKR1 : (1 : ℝ) ≤ K := by exact_mod_cast hK_ge1
    have hNR1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge1
    have hP_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (250 * A * E) := Real.one_le_rpow hMge1 (by positivity)
    set P : ℝ := (M : ℝ) ^ (250 * A * E)
    have hN_leP : (N : ℝ) ≤ P := hN_le
    have hF_leP : c₁_3 * ((M : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ≤ P := hF_le_big
    have hMsq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hMge1]
    have hKsq : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith only [hKR1]
    have h1_le_M2 : 1 ≤ (M : ℝ) ^ 2 := by nlinarith only [hMge1]
    have h1_le_K2 : 1 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith only [hKR1]
    have hSetup : (C_setup : ℝ) ≤ 100 * (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by
      have h1 : (C_setup : ℝ) =
          1 + 2 + 1 + (n : ℝ) * 3 + (n : ℝ) * 3 + 4 + (n : ℝ) * 9 + (n : ℝ) * (1 + ((K : ℝ) + 3)) +
          (n : ℝ) * 3 + ((K : ℝ) + 1) * (1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) + ((K : ℝ) + 1 + 2)) := by
        dsimp [C_setup]; push_cast; ring
      rw [h1]
      have hn1_sq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by nlinarith only [hnM, hMge1, hnnn]
      have hquad : ((K : ℝ) + 1) * (1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) + ((K : ℝ) + 1 + 2)) ≤
          20 * (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by
        have hinner : 1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) + ((K : ℝ) + 1 + 2) ≤
            15 * (M : ℝ) ^ 2 * ((K : ℝ) + 1) := by
          have h12 : 1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) + 2 ≤ 11 * (M : ℝ) ^ 2 := by
            nlinarith only [hn1_sq, h1_le_M2]
          nlinarith only [h12, h1_le_M2, hKR1]
        nlinarith only [hinner, hKR1]
      have hlin : 1 + 2 + 1 + (n : ℝ) * 3 + (n : ℝ) * 3 + 4 + (n : ℝ) * 9 +
          (n : ℝ) * (1 + ((K : ℝ) + 3)) + (n : ℝ) * 3 ≤
          40 * (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by
        have hMK : (M : ℝ) * ((K : ℝ) + 1) ≤ (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by
          nlinarith only [hMsq, hKsq, hMge1, hKR1]
        have hM1 : (M : ℝ) ≤ (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by nlinarith only [hMsq, h1_le_K2, hMge1]
        have h11 : (1 : ℝ) ≤ (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by nlinarith only [h1_le_M2, h1_le_K2]
        nlinarith only [hnM, hnnn, hKR1, hMK, hM1, h11]
      have hMK2_nn : 0 ≤ (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by positivity
      linarith only [hquad, hlin, hMK2_nn]
    have hFams : (K' : ℝ) * (1 + c₁_3 * ((M : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) + ((K' + 1 : ℕ) : ℝ)) ≤
        3 * ((K : ℝ) + 1) ^ 2 * P := by
      have h1 : 1 + c₁_3 * ((M : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) + ((K' + 1 : ℕ) : ℝ) ≤
          3 * ((K : ℝ) + 1) * P := by
        push_cast; nlinarith only [hF_leP, hK'R, hKR1, hP_ge1]
      have h2 : (K' : ℝ) * (3 * ((K : ℝ) + 1) * P) ≤ ((K : ℝ) + 1) * (3 * ((K : ℝ) + 1) * P) := by
        gcongr; linarith only [hK'R]
      nlinarith only [h1, h2, hK'nn]
    have hNloop : ((K' * (1 + (N + 2)) + 1 : ℕ) : ℝ) ≤ 5 * ((K : ℝ) + 1) * P := by
      push_cast; nlinarith only [hN_leP, hK'R, hKR1, hP_ge1, hK'nn]
    have hBody : (N : ℝ) * ((K' : ℝ) + ((2 * (n + 1) * (K' + 1) + (2 * n + 2) + 2 : ℕ) : ℝ)) ≤
        20 * (M : ℝ) * ((K : ℝ) + 1) * P := by
      have h1 : (K' : ℝ) + ((2 * (n + 1) * (K' + 1) + (2 * n + 2) + 2 : ℕ) : ℝ) ≤
          20 * (M : ℝ) * ((K : ℝ) + 1) := by
        push_cast; nlinarith only [hnM, hnnn, hK'R, hK'nn, hMge1, hKR1]
      nlinarith only [h1, hN_leP, hNR1, hMge1, hKR1]
    have hsum_le : (C_setup : ℝ) +
        (K' : ℝ) * (1 + c₁_3 * ((M : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) + ((K' + 1 : ℕ) : ℝ)) +
        ((K' * (1 + (N + 2)) + 1 : ℕ) : ℝ) +
        (N : ℝ) * ((K' : ℝ) + ((2 * (n + 1) * (K' + 1) + (2 * n + 2) + 2 : ℕ) : ℝ)) ≤
        200 * (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * P := by
      have hM2K2_nn : 0 ≤ (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by positivity
      have hSetupP : (C_setup : ℝ) ≤ 100 * (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * P := by
        nlinarith only [hSetup, hP_ge1, hM2K2_nn]
      have hFamsM : 3 * ((K : ℝ) + 1) ^ 2 * P ≤ 3 * (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * P := by
        have hKP : 0 ≤ ((K : ℝ) + 1) ^ 2 * P := by positivity
        nlinarith only [h1_le_M2, hKP]
      have hNloopM : 5 * ((K : ℝ) + 1) * P ≤ 5 * (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * P := by
        have h1 : ((K : ℝ) + 1) * P ≤ ((K : ℝ) + 1) ^ 2 * P := by nlinarith only [hKsq, hP_ge1]
        have h2 : ((K : ℝ) + 1) ^ 2 * P ≤ (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * P := by
          have hKP : 0 ≤ ((K : ℝ) + 1) ^ 2 * P := by positivity
          nlinarith only [h1_le_M2, hKP]
        linarith only [h1, h2]
      have hBodyM : 20 * (M : ℝ) * ((K : ℝ) + 1) * P ≤ 20 * (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * P := by
        have hMKP : (M : ℝ) * ((K : ℝ) + 1) ≤ (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by
          nlinarith only [hMsq, hKsq, hMge1, hKR1]
        nlinarith only [hMKP, hP_ge1]
      linarith only [hSetupP, hFams, hFamsM, hNloop, hNloopM, hBody, hBodyM]
    have hpow_tot : (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * P ≤
        (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
      calc (M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * P
          ≤ (M : ℝ) ^ (2 * E) * (M : ℝ) ^ (44 * E) * (M : ℝ) ^ (250 * A * E) := by gcongr
        _ = (M : ℝ) ^ ((250 * A + 46) * E) := by
            simp only [← Real.rpow_add hMpos]; congr 1; ring
        _ ≤ (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
            refine hMpow_mono ?_
            rw [show C2 * (1 + Real.log Delta) / ε ^ 3 = C2 * E by dsimp [E]; ring, hC2_eq]
            nlinarith only [hA, hE_ge1]
    have hδLM : 1 ≤ δ⁻¹ * LM_val := by nlinarith only [hδinv_gt1, hLM1]
    have htot_nn : 0 ≤ (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by positivity
    calc _ ≤ 200 * ((M : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * P) := by linarith only [hsum_le]
      _ ≤ 200 * (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by gcongr
      _ ≤ 1000 * δ⁻¹ * LM_val * (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
          nlinarith only [hδLM, htot_nn]
  have hbase_nn : 0 ≤ δ⁻¹ * LM_val * (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by positivity
  calc _ = (C_setup : ℝ) +
          (K' : ℝ) * (1 + c₁_3 * ((M : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) + ((K' + 1 : ℕ) : ℝ)) +
          ((K' * (1 + (N + 2)) + 1 : ℕ) : ℝ) +
          (N : ℝ) * ((K' : ℝ) + ((2 * (n + 1) * (K' + 1) + (2 * n + 2) + 2 : ℕ) : ℝ)) +
          (N : ℝ) * (c_est * (LM_val * (3 * (M : ℝ))) *
            (1 + ((2 * (M : ℝ)) * Delta / (ε₀ * e)) ^ 2) * (3 * (N : ℝ) * δ⁻¹)) := by ring
    _ ≤ (1000 + 180000 * c_est) * δ⁻¹ * LM_val * (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
          linarith only [h_non_oracle, h_oracle]
    _ ≤ C1 * δ⁻¹ * LM_val * (M : ℝ) ^ (C2 * (1 + Real.log Delta) / ε ^ 3) := by
          have hC1' : 1000 + 180000 * c_est ≤ C1 := by linarith only [hC1_ge, hc_est]
          nlinarith only [hC1', hbase_nn]

private lemma branch4_tail
    (n : ℕ) (I : Inst n) (ε δ c₁_3 c₂_3 c_est A : ℝ)
    (wdown : Fin n → ℝ) (ords : List (List (Fin n))) (fams : List (List (Fin n → ℕ)))
    (hn : 1 ≤ n) (hC : 1 ≤ I.C) (hw : I.wts.Pos) (hr : ∀ i, 0 ≤ I.r i) (hM : IsLaw I.pM)
    (hε : 0 < ε) (hbig : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hc_est : 0 < c_est) (hA_pos : 0 < A)
    (hwdown_bounds : ∀ i, I.wts.w i / (1 + ε / 5) ≤ wdown i ∧ wdown i ≤ I.wts.w i)
    (hwts'_Delta_le : (Weights.mk I.wts.w0 wdown).Delta ≤ I.wts.Delta)
    (horacle_w : ∀ (U : Fin n → ℕ) (δh : ℝ), 0 < δh →
      1 - δh ≤ (((estimate ⟨I.wts.w0, wdown⟩ I.r I.pM U (ε / 5) δh).run 0).toOuterMeasure
        {x | |x.1 - expR ⟨I.wts.w0, wdown⟩ I.r I.pM U| ≤ (ε / 5) * expR ⟨I.wts.w0, wdown⟩ I.r I.pM U}).toReal ∧
      ∀ x ∈ ((estimate ⟨I.wts.w0, wdown⟩ I.r I.pM U (ε / 5) δh).run 0).support,
        (x.2 : ℝ) ≤ c_est * ((supportSize I.pM : ℝ) + (n : ℝ) * ((norm1 U : ℝ) + 1)) *
          (1 + (((norm1 U : ℝ) + 1) * (n : ℝ) * (Weights.mk I.wts.w0 wdown).Delta / (((ε / 5) / (1 + ε / 5)) * (ε / 5))) ^ 2) *
          (1 + Real.log (max 1 δh⁻¹)))
    (hords_unif : ∀ o ∈ ords, (Weights.mk I.wts.w0 wdown).UniformOn o.toFinset)
    (hords_disj : (ords.map List.toFinset).Pairwise Disjoint)
    (hords_cov : ∀ i, ∃ o ∈ ords, i ∈ o.toFinset)
    (hords_len : (ords.length : ℝ) ≤ 2 * (1 + Real.log I.wts.Delta) / (ε / 5))
    (hF_bound_le : c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / (ε / 5) ^ 2) ≤ ((n * I.C : ℕ) : ℝ) ^ (A / (ε / 5) ^ 2))
    (hfa : List.Forall₂ (fun o F =>
      (F.length : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / (ε / 5) ^ 2) ∧
      IsUniversal ⟨I.wts.w0, wdown⟩ I.r I.pM I.C (ε / 5) o.toFinset F) ords fams) :
    let e := ε / 5
    let ε₀ := e / (1 + e)
    let M := n * I.C
    let wts' : Weights n := ⟨I.wts.w0, wdown⟩
    let E_tot := (1 + Real.log I.wts.Delta) / ε ^ 3
    let N := (fams.map List.length).prod
    (∀ F ∈ fams, 1 ≤ F.length) ∧
    1 ≤ N ∧
    (N : ℝ) ≤ (M : ℝ) ^ (250 * A * E_tot) ∧
    ProbSpec
      (foldProd fams (fun (best : (Fin n → ℕ) × Option ℝ) Vs => do
        let cand ← opn (2 * (n + 1) * (Vs.length + 1))
          ((ords.zip Vs).foldl (fun U p => swap p.1.toFinset U p.2) 0)
        let fits ← opn (2 * n + 2) (decide (∑ i, cand i ≤ I.C))
        if fits then do
          let est ← estimate wts' I.r I.pM cand e (δ / N)
          opn 2 (match best.2 with
            | none => (cand, some est)
            | some b => if b < est then (cand, some est) else best)
        else pure best) (0, none))
      (fun best => (1 - ε) * opt I ≤ expR I.wts I.r I.pM best.1)
      (fun best c => norm1 best.1 ≤ I.C ∧
        (c : ℝ) ≤ (N : ℝ) * ((ords.length : ℝ) +
          ((2 * (n + 1) * (ords.length + 1) + (2 * n + 2) + 2 : ℕ) : ℝ) +
          c_est * (LM I.pM * (3 * (M : ℝ))) *
            (1 + ((2 * (M : ℝ)) * I.wts.Delta / (ε₀ * e)) ^ 2) *
            (3 * (N : ℝ) * δ⁻¹)))
      (ENNReal.ofReal δ) := by
  intro e ε₀ M wts' E_tot N
  have he_pos : 0 < e := by positivity
  have he_lt : e < 1 / 5 := by dsimp [e]; linarith only [hbig]
  have h1e_pos : 0 < 1 + e := by linarith only [he_pos]
  have hε₀_pos : 0 < ε₀ := div_pos he_pos h1e_pos
  have hδinv_gt1 : 1 < δ⁻¹ := (one_lt_inv₀ hδ0).2 hδ1
  have hLM := supportSize_le_LM I.pM hM
  have hLM_nn : 0 ≤ LM I.pM := le_trans zero_le_one hLM.2.2
  have hopt_nn : 0 ≤ opt I := opt_nonneg I ⟨hn, hC, hw, hr, hM⟩
  have hwdown_pos : ∀ i, 0 < wdown i := fun i =>
    lt_of_lt_of_le (div_pos (hw.2 i) h1e_pos) (hwdown_bounds i).1
  have hwts'_pos : wts'.Pos := ⟨hw.1, hwdown_pos⟩
  have hwdown_ge_1me : ∀ i, (1 - e) * I.wts.w i ≤ wdown i := fun i => by
    refine le_trans ?_ (hwdown_bounds i).1
    rw [le_div_iff₀ h1e_pos]
    have h1me : (1 - e) * (1 + e) ≤ 1 := by nlinarith only [he_pos]
    have hwi := hw.2 i
    nlinarith only [h1me, hwi]
  have hwb' := weights_bounds hn wts' hwts'_pos
  have hfams_len : fams.length = ords.length := hfa.length_eq.symm
  have hfams_ne : ∀ F ∈ fams, 1 ≤ F.length := by
    intro F hF
    rcases List.forall₂_iff_get.1 hfa with ⟨hlen, hget⟩
    rcases List.mem_iff_getElem.1 hF with ⟨j, hj, rfl⟩
    have hj' : j < ords.length := hlen ▸ hj
    have huniv := (hget j hj' hj).2
    rcases huniv 0 (by simp [norm1]) with ⟨V, hV, _⟩
    exact List.length_pos_of_mem hV
  have hN_ge1 : 1 ≤ N := by
    dsimp [N]
    have : ∀ l : List (List (Fin n → ℕ)), (∀ F ∈ l, 1 ≤ F.length) → 1 ≤ (l.map List.length).prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons F t ih =>
          intro h
          simp only [List.map_cons, List.prod_cons]
          exact Nat.mul_pos (h F List.mem_cons_self) (ih fun G hG => h G (List.mem_cons_of_mem F hG))
    exact this fams hfams_ne
  have hN_bound : (N : ℝ) ≤ (M : ℝ) ^ (250 * A * E_tot) := by
    have hprod_le : (N : ℝ) ≤ ((M : ℝ) ^ (A / e ^ 2)) ^ fams.length := by
      dsimp [N]
      have hgen : ∀ (os : List (List (Fin n))) (fs : List (List (Fin n → ℕ))),
          List.Forall₂ (fun o F =>
            (F.length : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
            IsUniversal wts' I.r I.pM I.C e o.toFinset F) os fs →
          ((fs.map List.length).prod : ℝ) ≤ ((M : ℝ) ^ (A / e ^ 2)) ^ fs.length := by
        intro os fs h
        induction h with
        | nil => simp
        | @cons o F os' fs' hhead _ ih =>
            simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_mul]
            rw [show ((M : ℝ) ^ (A / e ^ 2)) ^ (fs'.length + 1) =
                ((M : ℝ) ^ (A / e ^ 2)) * ((M : ℝ) ^ (A / e ^ 2)) ^ fs'.length by rw [pow_succ']]
            exact mul_le_mul (le_trans hhead.1 hF_bound_le) ih (by positivity) (by positivity)
      exact hgen ords fams hfa
    have hM1_nat : 1 ≤ M := Nat.mul_pos hn hC
    calc (N : ℝ) ≤ ((M : ℝ) ^ (A / e ^ 2)) ^ fams.length := hprod_le
      _ = (M : ℝ) ^ ((A / e ^ 2) * (fams.length : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (Nat.zero_le M))]
      _ ≤ (M : ℝ) ^ (250 * A * E_tot) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1_nat) ?_
          have hflen : (fams.length : ℝ) ≤ 2 * (1 + Real.log I.wts.Delta) / e := by
            rw [hfams_len]; exact hords_len
          calc (A / e ^ 2) * (fams.length : ℝ)
              ≤ (A / e ^ 2) * (2 * (1 + Real.log I.wts.Delta) / e) := by gcongr
            _ = 250 * A * E_tot := by dsimp [E_tot, e]; ring
  set C_est_R : ℝ := c_est * (LM I.pM * (3 * (M : ℝ))) *
      (1 + ((2 * (M : ℝ)) * I.wts.Delta / (ε₀ * e)) ^ 2) * (3 * (N : ℝ) * δ⁻¹)
  set C_body : ℕ := 2 * (n + 1) * (ords.length + 1) + (2 * n + 2) + 2 + ⌊C_est_R⌋₊
  have hC_est_nn : 0 ≤ C_est_R := by
    dsimp [C_est_R]
    exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc_est) (mul_nonneg hLM_nn (by positivity))) (by positivity)) (by positivity)
  have hδh_pos : 0 < δ / (N : ℝ) := div_pos hδ0 (by exact_mod_cast (by omega : 0 < N))
  let candFn : List (Fin n → ℕ) → (Fin n → ℕ) :=
    fun Vs => (ords.zip Vs).foldl (fun U p => swap p.1.toFinset U p.2) 0
  let Inv : (List (Fin n → ℕ) → Prop) → ((Fin n → ℕ) × Option ℝ) → Prop :=
    fun P best =>
      (match best.2 with
       | none => True
       | some b => b ≤ (1 + e) * expR wts' I.r I.pM best.1) ∧
      (∀ Vs, P Vs → norm1 (candFn Vs) ≤ I.C →
        ∃ b, best.2 = some b ∧ (1 - e) * expR wts' I.r I.pM (candFn Vs) ≤ b)
  have hbody_ok : ∀ (Q : List (Fin n → ℕ) → Prop) (best : (Fin n → ℕ) × Option ℝ)
      (Vs : List (Fin n → ℕ)),
      List.Forall₂ (· ∈ ·) Vs fams → norm1 best.1 ≤ I.C →
      (∀ s, ∀ y ∈ ((do
          let cand ← opn (2 * (n + 1) * (Vs.length + 1)) (candFn Vs)
          let fits ← opn (2 * n + 2) (decide (∑ i, cand i ≤ I.C))
          if fits then do
            let est ← estimate wts' I.r I.pM cand e (δ / N)
            opn 2 (match best.2 with
              | none => (cand, some est)
              | some b => if b < est then (cand, some est) else best)
          else pure best).run s).support,
        s ≤ y.2 ∧ norm1 y.1.1 ≤ I.C ∧ y.2 - s ≤ C_body) ∧
      (Inv Q best → ∀ s, ((do
          let cand ← opn (2 * (n + 1) * (Vs.length + 1)) (candFn Vs)
          let fits ← opn (2 * n + 2) (decide (∑ i, cand i ≤ I.C))
          if fits then do
            let est ← estimate wts' I.r I.pM cand e (δ / N)
            opn 2 (match best.2 with
              | none => (cand, some est)
              | some b => if b < est then (cand, some est) else best)
          else pure best).run s).toOuterMeasure
        {y | ¬ Inv (fun u => Q u ∨ u = Vs) y.1} ≤ ENNReal.ofReal (δ / N)) := by
    intro Q best Vs hVs_fa hbest_feas
    have hVs_len : Vs.length = ords.length := hVs_fa.length_eq.trans hfams_len
    set cand := candFn Vs
    by_cases hfits : norm1 cand ≤ I.C
    · have hfits_sum : ∑ i, cand i ≤ I.C := hfits
      have hor := horacle_w cand (δ / N) hδh_pos
      have hor_cost_le : ∀ x ∈ ((estimate wts' I.r I.pM cand e (δ / N)).run 0).support,
          x.2 ≤ ⌊C_est_R⌋₊ := by
        intro x hx
        refine Nat.le_floor ?_
        have hc := hor.2 x hx
        have h1 : (supportSize I.pM : ℝ) + (n : ℝ) * ((norm1 cand : ℝ) + 1) ≤
            LM I.pM * (3 * (M : ℝ)) := by
          have hnc : (norm1 cand : ℝ) + 1 ≤ 2 * (I.C : ℝ) := by
            have h1' : (norm1 cand : ℝ) ≤ I.C := by exact_mod_cast hfits
            have hC1 : (1 : ℝ) ≤ I.C := by exact_mod_cast hC
            linarith only [h1', hC1]
          have hM_eq : (M : ℝ) = (n : ℝ) * (I.C : ℝ) := by dsimp [M]; push_cast; rfl
          have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.mul_pos hn hC)
          have hnnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hprod : (n : ℝ) * ((norm1 cand : ℝ) + 1) ≤ 2 * (M : ℝ) := by
            rw [hM_eq]; nlinarith only [hnc, hnnn]
          have hLM1 := hLM.2.1
          have hLM2 := hLM.2.2
          nlinarith only [hLM1, hLM2, hprod, hM1]
        have h2 : ((norm1 cand : ℝ) + 1) * (n : ℝ) * wts'.Delta / (ε₀ * e) ≤
            (2 * (M : ℝ)) * I.wts.Delta / (ε₀ * e) := by
          have hnc : (norm1 cand : ℝ) + 1 ≤ 2 * (I.C : ℝ) := by
            have h1' : (norm1 cand : ℝ) ≤ I.C := by exact_mod_cast hfits
            have hC1 : (1 : ℝ) ≤ I.C := by exact_mod_cast hC
            linarith only [h1', hC1]
          have hM_eq : (M : ℝ) = (n : ℝ) * (I.C : ℝ) := by dsimp [M]; push_cast; rfl
          have hnnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hprod : ((norm1 cand : ℝ) + 1) * (n : ℝ) ≤ 2 * (M : ℝ) := by
            rw [hM_eq]; nlinarith only [hnc, hnnn]
          have hDelta_nn : 0 ≤ wts'.Delta := le_trans zero_le_one hwb'.2.2.2.2.2.1
          gcongr
        have h3 : 1 + Real.log (max 1 (δ / (N : ℝ))⁻¹) ≤ 3 * (N : ℝ) * δ⁻¹ := by
          have hinv_eq : (δ / (N : ℝ))⁻¹ = (N : ℝ) * δ⁻¹ := by field_simp
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge1
          have hge1 : 1 ≤ (N : ℝ) * δ⁻¹ := by nlinarith only [hN1, hδinv_gt1]
          rw [hinv_eq, max_eq_right hge1]
          have hlog_le : Real.log ((N : ℝ) * δ⁻¹) ≤ (N : ℝ) * δ⁻¹ := by
            have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ) * δ⁻¹)
            linarith only [h]
          linarith only [hlog_le, hge1]
        calc (x.2 : ℝ)
            ≤ c_est * ((supportSize I.pM : ℝ) + (n : ℝ) * ((norm1 cand : ℝ) + 1)) *
                (1 + (((norm1 cand : ℝ) + 1) * (n : ℝ) * wts'.Delta / (ε₀ * e)) ^ 2) *
                (1 + Real.log (max 1 (δ / (N : ℝ))⁻¹)) := hc
          _ ≤ C_est_R := by
              dsimp [C_est_R]
              have hnn1 : 0 ≤ (supportSize I.pM : ℝ) + (n : ℝ) * ((norm1 cand : ℝ) + 1) := by positivity
              have hDelta_nn : 0 ≤ wts'.Delta := le_trans zero_le_one hwb'.2.2.2.2.2.1
              have hnn2 : 0 ≤ ((norm1 cand : ℝ) + 1) * (n : ℝ) * wts'.Delta / (ε₀ * e) :=
                div_nonneg (mul_nonneg (by positivity) hDelta_nn) (mul_nonneg (le_of_lt hε₀_pos) (le_of_lt he_pos))
              have hnn3 : 0 ≤ 1 + Real.log (max 1 (δ / (N : ℝ))⁻¹) := by
                have hln : 0 ≤ Real.log (max 1 (δ / (N : ℝ))⁻¹) := Real.log_nonneg (le_max_left _ _)
                linarith only [hln]
              gcongr
      have hps_est : ProbSpec (estimate wts' I.r I.pM cand e (δ / N))
          (fun est => |est - expR wts' I.r I.pM cand| ≤ e * expR wts' I.r I.pM cand)
          (fun _ c => c ≤ ⌊C_est_R⌋₊) (ENNReal.ofReal (δ / N)) :=
        ProbSpec_of_ShiftEquiv (ShiftEquiv_estimate wts' I.r I.pM cand e (δ / N))
          hor_cost_le (pmf_compl_le_ofReal _ _ (δ / N) (le_of_lt hδh_pos) hor.1)
      have hps_step : ∀ (G_end : ((Fin n → ℕ) × Option ℝ) → Prop),
          (∀ est, |est - expR wts' I.r I.pM cand| ≤ e * expR wts' I.r I.pM cand →
            G_end (match best.2 with
              | none => (cand, some est)
              | some b => if b < est then (cand, some est) else best)) →
          ProbSpec (do
              let cand' ← opn (2 * (n + 1) * (Vs.length + 1)) cand
              let fits ← opn (2 * n + 2) (decide (∑ i, cand' i ≤ I.C))
              if fits then do
                let est ← estimate wts' I.r I.pM cand' e (δ / N)
                opn 2 (match best.2 with
                  | none => (cand', some est)
                  | some b => if b < est then (cand', some est) else best)
              else pure best)
            G_end (fun res c => norm1 res.1 ≤ I.C ∧ c ≤ C_body) (ENNReal.ofReal (δ / N)) := by
        intro G_end hG_end
        refine ProbSpec_opn_bind (Supp₁ := fun res c => norm1 res.1 ≤ I.C ∧ c ≤ (2 * n + 2) + ⌊C_est_R⌋₊ + 2)
          ?_ (fun res c ⟨h1, h2⟩ => ⟨h1, by dsimp [C_body]; rw [hVs_len]; omega⟩)
        refine ProbSpec_opn_bind (Supp₁ := fun res c => norm1 res.1 ≤ I.C ∧ c ≤ ⌊C_est_R⌋₊ + 2)
          ?_ (fun res c ⟨h1, h2⟩ => ⟨h1, by omega⟩)
        simp only [decide_eq_true_eq, hfits_sum, ↓reduceIte]
        have hbind := ProbSpec_bind hps_est
          (Good₂ := G_end)
          (Supp₂ := fun _ _ res k => norm1 res.1 ≤ I.C ∧ k = 2)
          (err₂ := 0)
          (Supp₃ := fun res k => norm1 res.1 ≤ I.C ∧ k ≤ ⌊C_est_R⌋₊ + 2)
          (fun est _ _ => (ProbSpec_opn (Good := fun _ => True)
            (a := match best.2 with
              | none => (cand, some est)
              | some b => if b < est then (cand, some est) else best)
            trivial (Supp := fun (res : (Fin n → ℕ) × Option ℝ) k => norm1 res.1 ≤ I.C ∧ k = 2)
            ⟨by cases hb : best.2 with
                | none => exact hfits
                | some b => dsimp only; split_ifs; exact hfits; exact hbest_feas, rfl⟩ · |>.1))
          (fun est _ _ hgood => (ProbSpec_opn (hG_end est hgood)
            (Supp := fun _ _ => True) trivial · |>.2))
          (fun _ c₁ res c₂ hc₁ ⟨hres, hc₂⟩ => ⟨hres, by omega⟩)
        simpa using hbind
      refine ⟨fun s => (hps_step (fun _ => True) (fun _ _ => trivial) s).1, fun hIQ s => ?_⟩
      refine (hps_step (Inv fun u => Q u ∨ u = Vs) ?_ s).2
      intro est hest
      have hlo : (1 - e) * expR wts' I.r I.pM cand ≤ est := by
        have h := (abs_le.1 hest).1; linarith only [h]
      have hhi : est ≤ (1 + e) * expR wts' I.r I.pM cand := by
        have h := (abs_le.1 hest).2; linarith only [h]
      rcases hIQ with ⟨hIQ1, hIQ2⟩
      cases hb : best.2 with
      | none =>
          refine ⟨hhi, fun u hu huf => ?_⟩
          rcases hu with huQ | rfl
          · rcases hIQ2 u huQ huf with ⟨b, hsome, _⟩
            rw [hb] at hsome; simp at hsome
          · exact ⟨est, rfl, hlo⟩
      | some b =>
          rw [hb] at hIQ1
          by_cases hlt : b < est
          · simp only [if_pos hlt]
            refine ⟨hhi, fun u hu huf => ?_⟩
            rcases hu with huQ | rfl
            · rcases hIQ2 u huQ huf with ⟨b', hsome, hle⟩
              rw [hb] at hsome
              have hb' : b = b' := Option.some.inj hsome
              exact ⟨est, rfl, by linarith only [hle, hlt, hb']⟩
            · exact ⟨est, rfl, hlo⟩
          · simp only [if_neg hlt]
            refine ⟨by rw [hb]; exact hIQ1, fun u hu huf => ?_⟩
            rcases hu with huQ | rfl
            · exact hIQ2 u huQ huf
            · exact ⟨b, hb, by linarith only [hlo, hlt]⟩
    · have hfits_false : decide (∑ i, cand i ≤ I.C) = false := by
        simp only [decide_eq_false_iff_not]; exact hfits
      have hps_noop : ∀ (G_end : ((Fin n → ℕ) × Option ℝ) → Prop), G_end best →
          ProbSpec (do
              let cand' ← opn (2 * (n + 1) * (Vs.length + 1)) cand
              let fits ← opn (2 * n + 2) (decide (∑ i, cand' i ≤ I.C))
              if fits then do
                let est ← estimate wts' I.r I.pM cand' e (δ / N)
                opn 2 (match best.2 with
                  | none => (cand', some est)
                  | some b => if b < est then (cand', some est) else best)
              else pure best)
            G_end (fun res c => norm1 res.1 ≤ I.C ∧ c ≤ C_body) 0 := by
        intro G_end hGb
        refine ProbSpec_opn_bind (Supp₁ := fun res c => norm1 res.1 ≤ I.C ∧ c ≤ 2 * n + 2)
          ?_ (fun res c ⟨h1, h2⟩ => ⟨h1, by dsimp [C_body]; rw [hVs_len]; omega⟩)
        refine ProbSpec_opn_bind (Supp₁ := fun res c => norm1 res.1 ≤ I.C ∧ c = 0)
          ?_ (fun res c ⟨h1, h2⟩ => ⟨h1, by omega⟩)
        simp only [hfits_false, Bool.false_eq_true, ↓reduceIte]
        exact ProbSpec_pure hGb ⟨hbest_feas, rfl⟩
      refine ⟨fun s => (hps_noop (fun _ => True) trivial s).1, fun hIQ s => ?_⟩
      refine le_trans (hps_noop (Inv fun u => Q u ∨ u = Vs) ?_ s).2 bot_le
      refine ⟨hIQ.1, fun u hu huf => ?_⟩
      rcases hu with huQ | rfl
      · exact hIQ.2 u huQ huf
      · exact absurd huf hfits
  have hfp := ProbSpec_foldProd fams _ (fun best => norm1 best.1 ≤ I.C) Inv C_body
    (ENNReal.ofReal (δ / N)) hfams_ne hbody_ok
  obtain ⟨Uopt, hUopt_mem, hUopt_eq⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem_feasSet n I.C⟩
    (expR I.wts I.r I.pM)
  have hUopt_norm : norm1 Uopt ≤ I.C := (Finset.mem_filter.1 hUopt_mem).2
  have hL3 : (1 - e) * opt I ≤ expR wts' I.r I.pM Uopt := by
    unfold opt
    rw [hUopt_eq]
    exact lemma_3 I.wts hw I.r hr I.pM hM e he_pos wdown hwdown_pos
      (fun i => ⟨hwdown_ge_1me i, (hwdown_bounds i).2⟩) Uopt
  set cls : List (Finset (Fin n) × List (Fin n → ℕ)) :=
    (ords.zip fams).map fun p => (p.1.toFinset, p.2)
  have hcls_fst : cls.map Prod.fst = ords.map List.toFinset := by
    dsimp [cls]; rw [List.map_map]
    have hfst : (Prod.fst ∘ fun p : List (Fin n) × List (Fin n → ℕ) => (p.1.toFinset, p.2)) =
        (List.toFinset ∘ Prod.fst) := rfl
    rw [hfst, ← List.map_map, List.map_fst_zip (by omega)]
  have hcls_unif : ∀ p ∈ cls, wts'.UniformOn p.1 := by
    intro p hp
    rcases List.mem_map.1 hp with ⟨q, hq, rfl⟩
    exact hords_unif q.1 (List.of_mem_zip hq).1
  have hcls_univ : ∀ p ∈ cls, IsUniversal wts' I.r I.pM I.C e p.1 p.2 := by
    intro p hp
    rcases List.mem_map.1 hp with ⟨⟨o, F⟩, hq, rfl⟩
    rcases List.mem_iff_getElem.1 hq with ⟨j, hj, hjeq⟩
    rw [List.length_zip, hfams_len, min_self] at hj
    rw [List.getElem_zip] at hjeq
    have ho_eq : ords[j] = o := congrArg Prod.fst hjeq
    have hF_eq : fams[j]'(hfams_len ▸ hj) = F := congrArg Prod.snd hjeq
    have hfa_j := (List.forall₂_iff_get.1 hfa).2 j hj (hfams_len ▸ hj)
    simpa [ho_eq, hF_eq] using hfa_j.2
  have hcls_cov : ∀ i, ∃ p ∈ cls, i ∈ p.1 := by
    intro i
    rcases hords_cov i with ⟨o, ho, hio⟩
    rcases List.mem_iff_getElem.1 ho with ⟨j, hj, rfl⟩
    refine ⟨((ords[j]).toFinset, fams[j]'(hfams_len ▸ hj)), ?_, hio⟩
    refine List.mem_map.2 ⟨(ords[j], fams[j]'(hfams_len ▸ hj)), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨j, by rw [List.length_zip, hfams_len, min_self]; exact hj, by simp⟩
  obtain ⟨VsOpt, hVsOpt_fa, hL4_rev, hL4_norm⟩ := lemma_4 wts' hwts'_pos I.r hr I.pM hM I.C e he_pos
    cls (hcls_fst ▸ hords_disj) hcls_cov hcls_unif hcls_univ Uopt hUopt_norm
  have hVsOpt_fams : List.Forall₂ (· ∈ ·) VsOpt fams := by
    rw [List.forall₂_iff_get] at hVsOpt_fa ⊢
    have hclslen : cls.length = fams.length := by
      dsimp [cls]; rw [List.length_map, List.length_zip, hfams_len, min_self]
    refine ⟨by omega, fun j hj1 hj2 => ?_⟩
    have h := hVsOpt_fa.2 j (by omega) hj1
    have hget : cls[j]'(by omega) = ((ords[j]'(hfams_len ▸ hj2)).toFinset, fams[j]'hj2) := by
      dsimp [cls]; simp
    simpa [hget] using h
  have hfold_eq : (cls.zip VsOpt).foldl (fun U' q => swap q.1.1 U' q.2) Uopt = candFn VsOpt := by
    have hzip_eq : (cls.zip VsOpt).foldl (fun U' q => swap q.1.1 U' q.2) Uopt =
        (ords.zip VsOpt).foldl (fun U' p => swap p.1.toFinset U' p.2) Uopt := by
      have hlen : ords.length = fams.length := hfams_len.symm
      have hgen : ∀ (os : List (List (Fin n))) (fs : List (List (Fin n → ℕ)))
          (vs : List (Fin n → ℕ)) (U₀ : Fin n → ℕ),
          os.length = fs.length →
          (((os.zip fs).map fun p => (p.1.toFinset, p.2)).zip vs).foldl
            (fun U' q => swap q.1.1 U' q.2) U₀ =
          (os.zip vs).foldl (fun U' p => swap p.1.toFinset U' p.2) U₀ := by
        intro os
        induction os with
        | nil => intro _ _ _ _; simp
        | cons o t ih =>
            intro fs vs U₀ hlen'
            cases fs with
            | nil => simp at hlen'
            | cons F fs' =>
                cases vs with
                | nil => simp
                | cons V vs' =>
                    simp only [List.zip_cons_cons, List.map_cons, List.foldl_cons]
                    exact ih fs' vs' _ (by simpa using hlen')
      exact hgen ords fams VsOpt Uopt hlen
    rw [hzip_eq]
    funext i
    have hcov_zip : ∃ p ∈ (ords.zip VsOpt).map (fun q => (q.1.toFinset, q.2)), i ∈ p.1 := by
      rcases hords_cov i with ⟨o, ho, hio⟩
      rcases List.mem_iff_getElem.1 ho with ⟨j, hj, rfl⟩
      have hjV : j < VsOpt.length := by rw [hVsOpt_fams.length_eq, hfams_len]; exact hj
      refine ⟨((ords[j]).toFinset, VsOpt[j]), ?_, hio⟩
      refine List.mem_map.2 ⟨(ords[j], VsOpt[j]), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨j, by rw [List.length_zip]; omega, by simp⟩
    have hmap_fold : ∀ (U₀ : Fin n → ℕ),
        (ords.zip VsOpt).foldl (fun U p => swap p.1.toFinset U p.2) U₀ =
        ((ords.zip VsOpt).map fun q => (q.1.toFinset, q.2)).foldl (fun U p => swap p.1 U p.2) U₀ := by
      intro U₀; rw [List.foldl_map]
    dsimp only [candFn]
    rw [hmap_fold Uopt, hmap_fold 0]
    exact foldl_swap_indep _ Uopt 0 i hcov_zip
  rw [hfold_eq] at hL4_rev hL4_norm
  refine ⟨hfams_ne, hN_ge1, hN_bound, ?_⟩
  have herr_eq : ((fams.map List.length).prod : ℕ) * ENNReal.ofReal (δ / N) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hNne : ((fams.map List.length).prod : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    dsimp [N]
    exact mul_div_cancel₀ δ hNne
  have hps_fp : ProbSpec
      (foldProd fams (fun (best : (Fin n → ℕ) × Option ℝ) Vs => do
        let cand ← opn (2 * (n + 1) * (Vs.length + 1)) (candFn Vs)
        let fits ← opn (2 * n + 2) (decide (∑ i, cand i ≤ I.C))
        if fits then do
          let est ← estimate wts' I.r I.pM cand e (δ / N)
          opn 2 (match best.2 with
            | none => (cand, some est)
            | some b => if b < est then (cand, some est) else best)
        else pure best) (0, none))
      (Inv fun u => False ∨ List.Forall₂ (· ∈ ·) u fams)
      (fun best c => norm1 best.1 ≤ I.C ∧ c ≤ N * (fams.length + C_body))
      (ENNReal.ofReal δ) := by
    intro s
    exact ⟨hfp.1 (0, none) (by simp [norm1]) s,
           herr_eq ▸ hfp.2 (fun _ => False) (0, none) (by simp [norm1]) ⟨trivial, fun _ h => False.elim h⟩ s⟩
  refine ProbSpec_weaken hps_fp ?_ ?_ le_rfl
  · intro best _ _ hInv
    rcases hInv.2 VsOpt (Or.inr hVsOpt_fams) hL4_norm with ⟨b, hb_eq, hb_ge⟩
    have hb_le : b ≤ (1 + e) * expR wts' I.r I.pM best.1 := by
      have := hInv.1; rw [hb_eq] at this; exact this
    have hL5 : (1 - e) * expR wts' I.r I.pM best.1 ≤ expR I.wts I.r I.pM best.1 :=
      lemma_5 I.wts hw I.r hr I.pM hM e he_pos wdown hwdown_bounds best.1
    have hchain : (1 - e) ^ 4 * opt I ≤ (1 + e) * expR I.wts I.r I.pM best.1 := by
      have h1me_nn : 0 ≤ 1 - e := by linarith only [he_lt]
      have hstep1 : (1 - e) ^ 2 * opt I ≤ expR wts' I.r I.pM (candFn VsOpt) := by
        have h := mul_le_mul_of_nonneg_left hL3 h1me_nn
        nlinarith only [h, hL4_rev]
      have hstep2 : (1 - e) ^ 3 * opt I ≤ b := by
        have h := mul_le_mul_of_nonneg_left hstep1 h1me_nn
        nlinarith only [h, hb_ge]
      have hstep3 : (1 - e) ^ 3 * opt I ≤ (1 + e) * expR wts' I.r I.pM best.1 :=
        le_trans hstep2 hb_le
      have hstep4 := mul_le_mul_of_nonneg_left hstep3 h1me_nn
      have hstep5 := mul_le_mul_of_nonneg_left hL5 (le_of_lt h1e_pos)
      nlinarith only [hstep4, hstep5]
    have halg : (1 - ε) * (1 + e) ≤ (1 - e) ^ 4 := by
      have hε_eq : ε = 5 * e := by dsimp [e]; ring
      rw [hε_eq]
      have hdiff : (1 - e) ^ 4 - (1 - 5 * e) * (1 + e) = e ^ 2 * (11 - 4 * e + e ^ 2) := by ring
      have hpos_f : 0 ≤ 11 - 4 * e + e ^ 2 := by nlinarith only [he_pos, he_lt]
      have hsq : 0 ≤ e ^ 2 := sq_nonneg e
      nlinarith only [hdiff, hpos_f, hsq]
    have hmul : (1 - ε) * (1 + e) * opt I ≤ (1 + e) * expR I.wts I.r I.pM best.1 :=
      le_trans (mul_le_mul_of_nonneg_right halg hopt_nn) hchain
    nlinarith only [hmul, h1e_pos]
  · intro best c ⟨hnorm, hc⟩
    refine ⟨hnorm, ?_⟩
    have hcR : (c : ℝ) ≤ (N : ℝ) * ((fams.length : ℝ) + (C_body : ℝ)) := by exact_mod_cast hc
    have hCb : (C_body : ℝ) ≤
        ((2 * (n + 1) * (ords.length + 1) + (2 * n + 2) + 2 : ℕ) : ℝ) + C_est_R := by
      have hf := Nat.floor_le hC_est_nn
      dsimp [C_body]; push_cast; linarith only [hf]
    rw [hfams_len] at hcR
    calc (c : ℝ) ≤ (N : ℝ) * ((ords.length : ℝ) + (C_body : ℝ)) := hcR
      _ ≤ (N : ℝ) * ((ords.length : ℝ) +
          (((2 * (n + 1) * (ords.length + 1) + (2 * n + 2) + 2 : ℕ) : ℝ) + C_est_R)) := by gcongr
      _ = _ := by ring

end SolTheorem1

open SolTheorem1 in
theorem solution : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (n : ℕ) (I : Inst n), I.Valid → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 1 →
      1 - δ ≤ (((ptas I ε δ).run 0).toOuterMeasure
          {x | (1 - ε) * opt I ≤ expR I.wts I.r I.pM x.1}).toReal ∧
      ∀ x ∈ ((ptas I ε δ).run 0).support,
        norm1 x.1 ≤ I.C ∧
        (x.2 : ℝ) ≤ c₁ * δ⁻¹ * LM I.pM *
          ((n * I.C : ℕ) : ℝ) ^ (c₂ * (1 + Real.log I.wts.Delta) / ε ^ 3) := by
  obtain ⟨c₁_3, c₂_3, hc1_3, hc2_3, hthm3⟩ := theorem_3
  obtain ⟨c_est, hc_est, horacle⟩ := evaluation_oracle
  obtain ⟨c_dp, hc_dp, hdp⟩ := dp_regime
  set A : ℝ := 2 * Real.log (max 1 c₁_3) + c₂_3
  have hA_pos : 0 < A := by
    have : 0 ≤ Real.log (max 1 c₁_3) := Real.log_nonneg (le_max_left 1 c₁_3)
    dsimp [A]; linarith
  set C1 : ℝ := max 100 (c_dp + 200000 * c_est + 1000)
  set C2 : ℝ := 600 * A + 300
  have hC1_pos : 0 < C1 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC2_pos : 0 < C2 := by dsimp [C2]; linarith
  refine ⟨C1, C2, hC1_pos, hC2_pos, ?_⟩
  intro n I hI ε hε δ hδ0 hδ1
  rcases hI with ⟨hn, hC, hw, hr, hM⟩
  have hwb := weights_bounds hn I.wts hw
  have hLM := supportSize_le_LM I.pM hM
  have hopt_nn : 0 ≤ opt I := opt_nonneg I ⟨hn, hC, hw, hr, hM⟩
  have hδinv_gt1 : 1 < δ⁻¹ := (one_lt_inv₀ hδ0).2 hδ1
  have hMC_ge1 : (1 : ℝ) ≤ ((n * I.C : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hC
  have hlogD_nn : 0 ≤ Real.log I.wts.Delta := hwb.2.2.2.2.2.2
  have hexp_ge1 : (1 : ℝ) ≤ ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3) :=
    Real.one_le_rpow hMC_ge1 (by positivity)
  have hbound_geC1 : C1 ≤ C1 * δ⁻¹ * LM I.pM *
      ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3) := by
    have h12 : 1 ≤ δ⁻¹ * LM I.pM := by nlinarith [hLM.2.2]
    have h1 : 1 ≤ δ⁻¹ * LM I.pM * ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3) := by
      nlinarith
    nlinarith
  -- Branch 1: 1 ≤ ε
  by_cases hbig : 1 ≤ ε
  · have hps : ProbSpec (ptas I ε δ) (fun U => (1 - ε) * opt I ≤ expR I.wts I.r I.pM U)
        (fun U c => U = 0 ∧ c = 1) 0 := by
      unfold ptas
      refine ProbSpec_opn_bind (Supp₁ := fun U c => U = 0 ∧ c = 0) ?_ (fun U c ⟨h1, h2⟩ => ⟨h1, by omega⟩)
      simp only [decide_eq_true_eq, hbig, ↓reduceIte]
      refine ProbSpec_pure ?_ ⟨rfl, rfl⟩
      rw [expR_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hopt_nn
    rcases hps 0 with ⟨hsupp, hfail⟩
    refine ⟨pmf_ge_of_compl_le _ _ δ (le_of_lt hδ0) (le_trans hfail bot_le), ?_⟩
    intro x hx
    rcases (hsupp x hx).2 with ⟨hx1, hx2⟩
    refine ⟨by rw [hx1]; simp [norm1], ?_⟩
    have hx2' : x.2 = 1 := by omega
    have hx2R : (x.2 : ℝ) = 1 := by exact_mod_cast hx2'
    rw [hx2R]
    have h100 : (100 : ℝ) ≤ C1 := le_max_left _ _
    linarith only [h100, hbound_geC1]
  · push Not at hbig
    -- Branch 2: n * I.C ≤ 1
    by_cases htiny : n * I.C ≤ 1
    · have hn1 : n = 1 := by nlinarith
      have hC1_eq : I.C = 1 := by nlinarith
      have hopt_le_full : opt I ≤ expR I.wts I.r I.pM (fun _ => I.C) := by
        obtain ⟨Uopt, hUopt_mem, hUopt_eq⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem_feasSet n I.C⟩
          (expR I.wts I.r I.pM)
        unfold opt
        rw [hUopt_eq]
        have hUopt_norm : norm1 Uopt ≤ 1 := by
          have := (Finset.mem_filter.1 hUopt_mem).2; omega
        have i0 : Fin n := ⟨0, hn⟩
        have hall : ∀ j : Fin n, j = i0 := fun j => Fin.ext (by omega)
        have hUi0 : Uopt i0 ≤ 1 := by
          have : Uopt i0 ≤ norm1 Uopt :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
          omega
        by_cases h0 : Uopt i0 = 0
        · have hU0 : Uopt = 0 := funext fun j => by rw [hall j, h0]; rfl
          rw [hU0, expR_zero]
          exact expR_nonneg I.wts I.r hr I.pM hM _
        · have hU1 : Uopt = fun _ => I.C := funext fun j => by rw [hall j]; omega
          rw [hU1]
      have hps : ProbSpec (ptas I ε δ) (fun U => (1 - ε) * opt I ≤ expR I.wts I.r I.pM U)
          (fun U c => U = (fun _ => I.C) ∧ c = 1 + 2 + (n + 1)) 0 := by
        unfold ptas
        refine ProbSpec_opn_bind (Supp₁ := fun U c => U = (fun _ => I.C) ∧ c = 2 + (n + 1)) ?_
          (fun U c ⟨h1, h2⟩ => ⟨h1, by omega⟩)
        have hbig_f : decide (1 ≤ ε) = false := by simp [not_le.2 hbig]
        simp only [hbig_f, Bool.false_eq_true, ↓reduceIte]
        refine ProbSpec_opn_bind (Supp₁ := fun U c => U = (fun _ => I.C) ∧ c = n + 1) ?_
          (fun U c ⟨h1, h2⟩ => ⟨h1, by omega⟩)
        simp only [decide_eq_true_eq, htiny, ↓reduceIte]
        exact ProbSpec_opn (by nlinarith) ⟨rfl, rfl⟩
      rcases hps 0 with ⟨hsupp, hfail⟩
      refine ⟨pmf_ge_of_compl_le _ _ δ (le_of_lt hδ0) (le_trans hfail bot_le), ?_⟩
      intro x hx
      rcases (hsupp x hx).2 with ⟨hx1, hx2⟩
      refine ⟨?_, ?_⟩
      · rw [hx1]; unfold norm1; simp [hn1, hC1_eq]
      · have hx2' : x.2 = 5 := by omega
        have hx2R : (x.2 : ℝ) = 5 := by exact_mod_cast hx2'
        rw [hx2R]
        have h100 : (100 : ℝ) ≤ C1 := le_max_left _ _
        linarith only [h100, hbound_geC1]
    · -- Now ε < 1 and 2 ≤ n * I.C
      have hM2 : 2 ≤ n * I.C := by omega
      set M : ℕ := n * I.C
      set e : ℝ := ε / 5
      have he_pos : 0 < e := by positivity
      have he_lt : e < 1 / 5 := by dsimp [e]; linarith
      have he_le1 : e ≤ 1 := by linarith
      have h1e_pos : 0 < 1 + e := by linarith
      have hlog1e_pos : 0 < Real.log (1 + e) := Real.log_pos (by linarith)
      have hlog1e_ge : e / 2 ≤ Real.log (1 + e) := half_mul_le_log_one_add e he_pos he_le1
      have hwmax_fold : (List.finRange n).foldl (fun acc i => max acc (I.wts.w i)) 0 = I.wts.wmax := by
        rw [← List.foldl_map, foldl_eq_foldr_of_comm_assoc max max_assoc max_comm]
        rfl
      have hwmin_fold : (List.finRange n).foldl (fun acc i => min acc (I.wts.w i)) I.wts.wmax = I.wts.wmin := by
        rw [← List.foldl_map, foldl_eq_foldr_of_comm_assoc min min_assoc min_comm]
        rfl
      -- Branch 3: DP-amenable regime
      by_cases hdp_reg : I.wts.wmax ≤ e * I.wts.w0 / n
      · have hdp_res := (hdp n I.wts hn hw I.r hr I.pM hM I.C hC e he_pos hdp_reg).2
        have hps_dp : ProbSpec (dpSolve I.wts I.r I.pM I.C)
            (fun U => (1 - ε) * opt I ≤ expR I.wts I.r I.pM U)
            (fun U c => norm1 U ≤ I.C ∧ (c : ℝ) ≤ c_dp * n * (I.C : ℝ) ^ 2 * LM I.pM) 0 := by
          refine ProbSpec_of_ShiftEquiv (ShiftEquiv_dpSolve I.wts I.r I.pM I.C) ?_ ?_
          · intro y hy
            have h := hdp_res y hy
            exact ⟨h.1, h.2.2.2⟩
          · refine le_of_eq (pmf_compl_zero_of_support _ _ fun y hy => ?_)
            have h := (hdp_res y hy).2.1
            have h1 : (1 - ε) * opt I ≤ (1 - e) * opt I := by
              have : e ≤ ε := by dsimp [e]; linarith
              nlinarith
            exact le_trans h1 h
        have hps : ProbSpec (ptas I ε δ)
            (fun U => (1 - ε) * opt I ≤ expR I.wts I.r I.pM U)
            (fun U c => norm1 U ≤ I.C ∧
              (0 : ℝ) + (c : ℝ) ≤ (1 + 2 + 1 + n * 3 + n * 3 + 4 : ℕ) + c_dp * n * (I.C : ℝ) ^ 2 * LM I.pM) 0 := by
          unfold ptas
          refine ProbSpec_opn_add ?_
          have hbig_f : decide (1 ≤ ε) = false := by simp [not_le.2 hbig]
          simp only [hbig_f, Bool.false_eq_true, ↓reduceIte]
          refine ProbSpec_opn_add ?_
          have htiny_f : decide (n * I.C ≤ 1) = false := by simp [show ¬n * I.C ≤ 1 from htiny]
          simp only [htiny_f, Bool.false_eq_true, ↓reduceIte]
          refine ProbSpec_opn_add ?_
          have hwm_ps : ProbSpec (foldP (List.finRange n) (fun acc i => opn 2 (max acc (I.wts.w i))) 0)
              (fun _ => True) (fun res c => res = I.wts.wmax ∧ c ≤ n * 3) 0 := by
            refine ProbSpec_weaken (ProbSpec_foldP_det (List.finRange n) _ (fun acc i => max acc (I.wts.w i)) 2 0
              (fun acc i _ => ProbSpec_opn trivial ⟨rfl, le_rfl⟩)) (fun _ _ _ h => h) ?_ le_rfl
            intro res c ⟨h1, h2⟩
            exact ⟨by rw [h1, hwmax_fold], by simpa [List.length_finRange] using h2⟩
          refine ProbSpec_bind0_add hwm_ps ?_
          have hwmn_ps : ProbSpec (foldP (List.finRange n) (fun acc i => opn 2 (min acc (I.wts.w i))) I.wts.wmax)
              (fun _ => True) (fun res c => res = I.wts.wmin ∧ c ≤ n * 3) 0 := by
            refine ProbSpec_weaken (ProbSpec_foldP_det (List.finRange n) _ (fun acc i => min acc (I.wts.w i)) 2 I.wts.wmax
              (fun acc i _ => ProbSpec_opn trivial ⟨rfl, le_rfl⟩)) (fun _ _ _ h => h) ?_ le_rfl
            intro res c ⟨h1, h2⟩
            exact ⟨by rw [h1, hwmin_fold], by simpa [List.length_finRange] using h2⟩
          refine ProbSpec_bind0_add hwmn_ps ?_
          refine ProbSpec_opn_add ?_
          have hdp_reg' : I.wts.wmax ≤ ε / 5 * I.wts.w0 / n := hdp_reg
          simp only [decide_eq_true_eq, hdp_reg', ↓reduceIte]
          refine ProbSpec_weaken hps_dp (fun _ _ _ h => h) ?_ le_rfl
          intro U c ⟨hU, hc⟩
          refine ⟨hU, ?_⟩
          have hsum_eq : (0 : ℝ) + ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) +
              ((n * 3 : ℕ) : ℝ) + ((n * 3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) =
              ((1 + 2 + 1 + n * 3 + n * 3 + 4 : ℕ) : ℝ) := by push_cast; ring
          linarith only [hsum_eq, hc]
        rcases hps 0 with ⟨hsupp, hfail⟩
        refine ⟨pmf_ge_of_compl_le _ _ δ (le_of_lt hδ0) (le_trans hfail bot_le), ?_⟩
        intro x hx
        rcases (hsupp x hx).2 with ⟨hnorm, hcost⟩
        refine ⟨hnorm, ?_⟩
        have hLM_nn : 0 ≤ LM I.pM := le_trans zero_le_one hLM.2.2
        have hcost' : (x.2 : ℝ) ≤ (c_dp + 14) * ((n * I.C : ℕ) : ℝ) ^ 2 * LM I.pM := by
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hCR : (1 : ℝ) ≤ I.C := by exact_mod_cast hC
          have hMC_eq : ((n * I.C : ℕ) : ℝ) = (n : ℝ) * (I.C : ℝ) := by push_cast; rfl
          have h1 : ((1 + 2 + 1 + n * 3 + n * 3 + 4 : ℕ) : ℝ) ≤ 14 * ((n * I.C : ℕ) : ℝ) ^ 2 * LM I.pM := by
            rw [hMC_eq]
            have hnC : (n : ℝ) ≤ (n : ℝ) * (I.C : ℝ) := by nlinarith only [hnR, hCR]
            have hsq : (n : ℝ) ≤ ((n : ℝ) * (I.C : ℝ)) ^ 2 := by nlinarith only [hnR, hnC]
            have h1sq : (1 : ℝ) ≤ ((n : ℝ) * (I.C : ℝ)) ^ 2 := by nlinarith only [hnR, hsq]
            have hpre : ((1 + 2 + 1 + n * 3 + n * 3 + 4 : ℕ) : ℝ) = 8 + 6 * (n : ℝ) := by push_cast; ring
            rw [hpre]
            nlinarith only [hsq, h1sq, hLM.2.2]
          have h2 : c_dp * (n : ℝ) * (I.C : ℝ) ^ 2 * LM I.pM ≤
              c_dp * ((n * I.C : ℕ) : ℝ) ^ 2 * LM I.pM := by
            rw [hMC_eq]
            have hle : (n : ℝ) * (I.C : ℝ) ^ 2 ≤ ((n : ℝ) * (I.C : ℝ)) ^ 2 := by
              have hC2nn : 0 ≤ (I.C : ℝ) ^ 2 := by positivity
              have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hnR]
              nlinarith only [hn2, hC2nn]
            have hdp_lm : 0 ≤ c_dp * LM I.pM := mul_nonneg (le_of_lt hc_dp) hLM_nn
            nlinarith only [hle, hdp_lm]
          have hxsub : ((x.2 - 0 : ℕ) : ℝ) = (x.2 : ℝ) := by simp
          rw [hxsub] at hcost
          linarith only [hcost, h1, h2]
        have hsq_le_rpow : ((n * I.C : ℕ) : ℝ) ^ (2 : ℝ) ≤
            ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3) := by
          refine Real.rpow_le_rpow_of_exponent_le hMC_ge1 ?_
          have h1 : (2 : ℝ) ≤ C2 := by dsimp [C2]; linarith only [hA_pos]
          have h2 : (1 : ℝ) ≤ (1 + Real.log I.wts.Delta) / ε ^ 3 := by
            rw [one_le_div (pow_pos hε 3)]
            have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε, hbig]
            have hε3 : ε ^ 3 ≤ 1 := by nlinarith only [hε, hbig, hε2]
            linarith only [hε3, hlogD_nn]
          rw [mul_div_assoc]
          nlinarith only [h1, h2]
        have hsq_eq : ((n * I.C : ℕ) : ℝ) ^ 2 = ((n * I.C : ℕ) : ℝ) ^ (2 : ℝ) := by norm_cast
        have hC1_ge : c_dp + 14 ≤ C1 := by
          have hmax : c_dp + 200000 * c_est + 1000 ≤ C1 := le_max_right _ _
          linarith only [hmax, hc_est]
        rw [hsq_eq] at hcost'
        have h1 : (c_dp + 14) * ((n * I.C : ℕ) : ℝ) ^ (2 : ℝ) * LM I.pM ≤
            C1 * ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3) * LM I.pM := by
          gcongr
        have h2 : C1 * ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3) * LM I.pM ≤
            C1 * δ⁻¹ * LM I.pM * ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3) := by
          have hnn : 0 ≤ C1 * LM I.pM * ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3) :=
            mul_nonneg (mul_nonneg (le_of_lt hC1_pos) hLM_nn) (by positivity)
          nlinarith only [hδinv_gt1, hnn]
        linarith only [hcost', h1, h2]
      · -- Branch 4: Sampling-amenable regime
        push Not at hdp_reg
        set kcl : Fin n → ℕ := fun i => ⌊Real.log (I.wts.w i / I.wts.wmin) / Real.log (1 + e)⌋₊ + 1
        set wdown : Fin n → ℝ := fun i => (1 + e) ^ (kcl i - 1) * I.wts.wmin
        set wts' : Weights n := ⟨I.wts.w0, wdown⟩
        set K : ℕ := (List.finRange n).foldl (fun acc i => max acc (kcl i)) 0
        set ords : List (List (Fin n)) := ((List.range (K + 1)).map (classOrder I.r kcl)).filter (· ≠ [])
        have hkcl_ge1 : ∀ i, 1 ≤ kcl i := fun i => by dsimp [kcl]; omega
        have hkcl_le_K : ∀ i, kcl i ≤ K := fun i => by
          have h1 : K = ((List.finRange n).map kcl).foldr max 0 := by
            dsimp [K]; rw [← List.foldl_map, foldl_eq_foldr_of_comm_assoc max max_assoc max_comm]
          rw [h1]
          exact (foldr_max_ge_mem _ 0).2 (kcl i) (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
        have hK_ge1 : 1 ≤ K := le_trans (hkcl_ge1 ⟨0, hn⟩) (hkcl_le_K ⟨0, hn⟩)
        have hK_le : (K : ℝ) ≤ 2 * (1 + Real.log I.wts.Delta) / e := by
          have hK_ex : ∃ i, K = kcl i := by
            have h1 : K = ((List.finRange n).map kcl).foldr max 0 := by
              dsimp [K]; rw [← List.foldl_map, foldl_eq_foldr_of_comm_assoc max max_assoc max_comm]
            rcases foldr_max_eq_or_mem ((List.finRange n).map kcl) 0 with h0 | hmem
            · exfalso; rw [← h1] at h0; omega
            · rw [← h1] at hmem
              rcases List.mem_map.1 hmem with ⟨i, _, hi⟩
              exact ⟨i, hi.symm⟩
          rcases hK_ex with ⟨iK, hiK⟩
          rw [hiK]
          have h1 : (kcl iK : ℝ) ≤ Real.log (I.wts.w iK / I.wts.wmin) / Real.log (1 + e) + 1 := by
            dsimp [kcl]; push_cast
            have hf := Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hwb.2.2.2.2.1).2 (hwb.2.2.1 iK)))
              (le_of_lt hlog1e_pos))
            linarith only [hf]
          have h2 : Real.log (I.wts.w iK / I.wts.wmin) / Real.log (1 + e) ≤ 2 * Real.log I.wts.Delta / e := by
            calc Real.log (I.wts.w iK / I.wts.wmin) / Real.log (1 + e)
                ≤ Real.log I.wts.Delta / Real.log (1 + e) := by
                  gcongr
                  · exact div_pos (hw.2 iK) hwb.2.2.2.2.1
                  · exact div_le_div_of_nonneg_right (hwb.1 iK) (le_of_lt hwb.2.2.2.2.1)
              _ ≤ Real.log I.wts.Delta / (e / 2) :=
                  div_le_div_of_nonneg_left hlogD_nn (by positivity) hlog1e_ge
              _ = 2 * Real.log I.wts.Delta / e := by ring
          have h3 : (1 : ℝ) ≤ 2 / e := by rw [le_div_iff₀ he_pos]; linarith only [he_lt]
          rw [show 2 * (1 + Real.log I.wts.Delta) / e = 2 * Real.log I.wts.Delta / e + 2 / e by ring]
          linarith only [h1, h2, h3]
        have hwdown_bounds : ∀ i, I.wts.w i / (1 + e) ≤ wdown i ∧ wdown i ≤ I.wts.w i := by
          intro i
          have hratio_ge1 : 1 ≤ I.wts.w i / I.wts.wmin := (one_le_div hwb.2.2.2.2.1).2 (hwb.2.2.1 i)
          have hratio_pos : 0 < I.wts.w i / I.wts.wmin := lt_of_lt_of_le zero_lt_one hratio_ge1
          set m : ℕ := ⌊Real.log (I.wts.w i / I.wts.wmin) / Real.log (1 + e)⌋₊
          have hm_le : (m : ℝ) ≤ Real.log (I.wts.w i / I.wts.wmin) / Real.log (1 + e) :=
            Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) (le_of_lt hlog1e_pos))
          have hm_lt : Real.log (I.wts.w i / I.wts.wmin) / Real.log (1 + e) < (m : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hpow_le : (1 + e) ^ m ≤ I.wts.w i / I.wts.wmin := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1e_pos, ← Real.exp_log hratio_pos]
            exact Real.exp_le_exp.2 (by rw [mul_comm]; exact (le_div_iff₀ hlog1e_pos).1 hm_le)
          have hpow_gt : I.wts.w i / I.wts.wmin < (1 + e) ^ (m + 1) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1e_pos, ← Real.exp_log hratio_pos]
            apply Real.exp_lt_exp.2
            push_cast
            have hlt := (div_lt_iff₀ hlog1e_pos).1 hm_lt
            linarith only [hlt]
          have hwdown_eq : wdown i = (1 + e) ^ m * I.wts.wmin := rfl
          rw [hwdown_eq]
          constructor
          · rw [div_le_iff₀ h1e_pos]
            have h1 : I.wts.w i < (1 + e) ^ (m + 1) * I.wts.wmin :=
              (div_lt_iff₀ hwb.2.2.2.2.1).1 hpow_gt
            rw [pow_succ'] at h1
            linarith only [h1]
          · exact (le_div_iff₀ hwb.2.2.2.2.1).1 hpow_le
        have hwdown_pos : ∀ i, 0 < wdown i := fun i =>
          lt_of_lt_of_le (div_pos (hw.2 i) h1e_pos) (hwdown_bounds i).1
        have hwts'_pos : wts'.Pos := ⟨hw.1, hwdown_pos⟩
        have hwdown_ge_1me : ∀ i, (1 - e) * I.wts.w i ≤ wdown i := fun i => by
          refine le_trans ?_ (hwdown_bounds i).1
          rw [le_div_iff₀ h1e_pos]
          have h1me : (1 - e) * (1 + e) ≤ 1 := by nlinarith only [he_pos]
          have hwi := hw.2 i
          nlinarith only [h1me, hwi]
        have hwb' := weights_bounds hn wts' hwts'_pos
        have hwts'_Delta_le : wts'.Delta ≤ I.wts.Delta := by
          have hwmax'_le : wts'.wmax ≤ I.wts.wmax := by
            rcases hwb'.2.1 with ⟨i, hi⟩
            rw [← hi]; exact le_trans (hwdown_bounds i).2 (hwb.1 i)
          have hwmin'_ge : I.wts.wmin ≤ wts'.wmin := by
            rcases hwb'.2.2.2.1 with ⟨i, hi⟩
            rw [← hi]
            have h1 : (1 : ℝ) ≤ (1 + e) ^ (kcl i - 1) := one_le_pow₀ (by linarith only [he_pos])
            have hwmin_pos := hwb.2.2.2.2.1
            dsimp [wts', wdown]; nlinarith only [h1, hwmin_pos]
          exact div_le_div₀ (le_of_lt (lt_of_lt_of_le hwb.2.2.2.2.1 (by rcases hwb.2.2.2.1 with ⟨i, hi⟩; exact hi ▸ hwb.1 i)))
            hwmax'_le hwb.2.2.2.2.1 hwmin'_ge
        set ε₀ : ℝ := e / (1 + e)
        have hε₀_pos : 0 < ε₀ := div_pos he_pos h1e_pos
        have hε₀_le1 : ε₀ ≤ 1 := (div_le_one h1e_pos).2 (by linarith only [he_pos])
        have hε₀_reg : ε₀ * wts'.w0 / n < wts'.wmax := by
          rcases hwb.2.1 with ⟨imax, himax⟩
          have h1 : I.wts.wmax / (1 + e) ≤ wts'.wmax :=
            le_trans (himax ▸ (hwdown_bounds imax).1) (hwb'.1 imax)
          have h2 : ε₀ * wts'.w0 / n = (e * I.wts.w0 / n) / (1 + e) := by
            dsimp [ε₀, wts']; ring
          rw [h2]
          exact lt_of_lt_of_le (div_lt_div_of_pos_right hdp_reg h1e_pos) h1
        have hords_props : (∀ o ∈ ords, IsPriceOrder I.r o.toFinset o ∧ wts'.UniformOn o.toFinset) ∧
            (ords.map List.toFinset).Pairwise Disjoint ∧
            (∀ i, ∃ o ∈ ords, i ∈ o.toFinset) ∧
            ords.length ≤ K ∧ 1 ≤ ords.length := by
          have hmem_ords : ∀ o, o ∈ ords ↔ ∃ k ≤ K, o = classOrder I.r kcl k ∧ o ≠ [] := by
            intro o
            simp only [ords, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, ne_eq]
            constructor
            · rintro ⟨⟨k, hk, rfl⟩, hne⟩; exact ⟨k, by omega, rfl, hne⟩
            · rintro ⟨k, hk, rfl, hne⟩; exact ⟨⟨k, by omega, rfl⟩, hne⟩
          have h1 : ∀ o ∈ ords, IsPriceOrder I.r o.toFinset o ∧ wts'.UniformOn o.toFinset := by
            intro o ho
            rcases (hmem_ords o).1 ho with ⟨k, _, rfl, _⟩
            have hco := classOrder_props I.r kcl k
            refine ⟨hco.2, fun i hi j hj => ?_⟩
            have hik : kcl i = k := (hco.1 i).1 (List.mem_toFinset.1 hi)
            have hjk : kcl j = k := (hco.1 j).1 (List.mem_toFinset.1 hj)
            dsimp [wts', wdown]; rw [hik, hjk]
          have h2 : (ords.map List.toFinset).Pairwise Disjoint := by
            have hpair_range : (List.range (K + 1)).Pairwise (· ≠ ·) := List.nodup_range
            have hpair_map : ((List.range (K + 1)).map (classOrder I.r kcl)).Pairwise
                (fun o₁ o₂ => Disjoint o₁.toFinset o₂.toFinset) := by
              rw [List.pairwise_map]
              refine hpair_range.imp fun {k₁ k₂} hne => ?_
              refine Finset.disjoint_left.2 fun i hi₁ hi₂ => ?_
              have h1 := ((classOrder_props I.r kcl k₁).1 i).1 (List.mem_toFinset.1 hi₁)
              have h2 := ((classOrder_props I.r kcl k₂).1 i).1 (List.mem_toFinset.1 hi₂)
              exact hne (h1.symm.trans h2)
            rw [List.pairwise_map]
            exact hpair_map.filter _
          have h3 : ∀ i, ∃ o ∈ ords, i ∈ o.toFinset := by
            intro i
            refine ⟨classOrder I.r kcl (kcl i), (hmem_ords _).2 ⟨kcl i, hkcl_le_K i, rfl, ?_⟩, ?_⟩
            · intro hemp
              have := ((classOrder_props I.r kcl (kcl i)).1 i).2 rfl
              rw [hemp] at this; simp at this
            · exact List.mem_toFinset.2 (((classOrder_props I.r kcl (kcl i)).1 i).2 rfl)
          have h4 : ords.length ≤ K := by
            have h0_empty : classOrder I.r kcl 0 = [] := by
              by_contra hne
              rcases List.exists_mem_of_ne_nil _ hne with ⟨i, hi⟩
              have := ((classOrder_props I.r kcl 0).1 i).1 hi
              have := hkcl_ge1 i
              omega
            have hrange : List.range (K + 1) = 0 :: (List.range K).map (· + 1) := by
              rw [List.range_succ_eq_map]
            dsimp [ords]
            rw [hrange, List.map_cons, List.filter_cons, h0_empty]
            simp only [not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            calc ((((List.range K).map (· + 1)).map (classOrder I.r kcl)).filter (· ≠ [])).length
                ≤ (((List.range K).map (· + 1)).map (classOrder I.r kcl)).length := List.length_filter_le _ _
              _ = K := by simp
          have h5 : 1 ≤ ords.length := by
            rcases h3 ⟨0, hn⟩ with ⟨o, ho, _⟩
            exact List.length_pos_of_mem ho
          exact ⟨h1, h2, h3, h4, h5⟩
        set E_tot : ℝ := (1 + Real.log I.wts.Delta) / ε ^ 3
        have hF_bound_le : c₁_3 * ((M : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ≤ (M : ℝ) ^ (A / e ^ 2) := by
          have hc1_le : c₁_3 ≤ (M : ℝ) ^ (2 * Real.log (max 1 c₁_3)) := by
            calc c₁_3 ≤ max 1 c₁_3 := le_max_right 1 c₁_3
              _ = Real.exp (Real.log (max 1 c₁_3)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 c₁_3))).symm
              _ ≤ (M : ℝ) ^ (2 * Real.log (max 1 c₁_3)) :=
                  exp_le_rpow_of_ge2 hM2 (Real.log_nonneg (le_max_left 1 c₁_3))
          have hpow1 : (M : ℝ) ^ (2 * Real.log (max 1 c₁_3)) ≤ (M : ℝ) ^ (2 * Real.log (max 1 c₁_3) / e ^ 2) := by
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M)) ?_
            have hnn : 0 ≤ 2 * Real.log (max 1 c₁_3) :=
              mul_nonneg (by norm_num) (Real.log_nonneg (le_max_left 1 c₁_3))
            have he2 : e ^ 2 ≤ 1 := by nlinarith only [he_pos, he_lt]
            rw [le_div_iff₀ (pow_pos he_pos 2)]; nlinarith only [hnn, he2]
          calc c₁_3 * ((M : ℕ) : ℝ) ^ (c₂_3 / e ^ 2)
              ≤ (M : ℝ) ^ (2 * Real.log (max 1 c₁_3) / e ^ 2) * (M : ℝ) ^ (c₂_3 / e ^ 2) := by
                gcongr; exact le_trans hc1_le hpow1
            _ = (M : ℝ) ^ (2 * Real.log (max 1 c₁_3) / e ^ 2 + c₂_3 / e ^ 2) :=
                (Real.rpow_add (by exact_mod_cast (by omega : 0 < M)) _ _).symm
            _ = (M : ℝ) ^ (A / e ^ 2) := by dsimp [A]; ring_nf
        have htail : ∀ (fams : List (List (Fin n → ℕ))),
            List.Forall₂ (fun o F =>
              (F.length : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
              IsUniversal wts' I.r I.pM I.C e o.toFinset F) ords fams →
            let N := (fams.map List.length).prod
            (∀ F ∈ fams, 1 ≤ F.length) ∧
            1 ≤ N ∧
            (N : ℝ) ≤ (M : ℝ) ^ (250 * A * E_tot) ∧
            ProbSpec
              (foldProd fams (fun (best : (Fin n → ℕ) × Option ℝ) Vs => do
                let cand ← opn (2 * (n + 1) * (Vs.length + 1))
                  ((ords.zip Vs).foldl (fun U p => swap p.1.toFinset U p.2) 0)
                let fits ← opn (2 * n + 2) (decide (∑ i, cand i ≤ I.C))
                if fits then do
                  let est ← estimate wts' I.r I.pM cand e (δ / N)
                  opn 2 (match best.2 with
                    | none => (cand, some est)
                    | some b => if b < est then (cand, some est) else best)
                else pure best) (0, none))
              (fun best => (1 - ε) * opt I ≤ expR I.wts I.r I.pM best.1)
              (fun best c => norm1 best.1 ≤ I.C ∧
                (c : ℝ) ≤ (N : ℝ) * ((ords.length : ℝ) +
                  ((2 * (n + 1) * (ords.length + 1) + (2 * n + 2) + 2 : ℕ) : ℝ) +
                  c_est * (LM I.pM * (3 * (M : ℝ))) *
                    (1 + ((2 * (M : ℝ)) * I.wts.Delta / (ε₀ * e)) ^ 2) *
                    (3 * (N : ℝ) * δ⁻¹)))
              (ENNReal.ofReal δ) := fun fams hfa =>
          branch4_tail n I ε δ c₁_3 c₂_3 c_est A wdown ords fams
            hn hC hw hr hM hε hbig hδ0 hδ1 hc_est hA_pos hwdown_bounds hwts'_Delta_le
            (fun U δh hδh => horacle n wts' hn hwts'_pos I.r hr I.pM hM ε₀ hε₀_pos hε₀_le1 hε₀_reg U e δh he_pos hδh)
            (fun o ho => (hords_props.1 o ho).2) hords_props.2.1 hords_props.2.2.1
            (le_trans (by exact_mod_cast hords_props.2.2.2.1) hK_le) hF_bound_le hfa
        -- Now chain the entire Branch 4 of `ptas`!
        have hfam_thm3 : ∀ o, IsPriceOrder I.r o.toFinset o → wts'.UniformOn o.toFinset →
            ∀ x ∈ ((family I.r o I.C e).run 0).support,
              (x.1.length : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
              (x.2 : ℝ) ≤ c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) ∧
              IsUniversal wts' I.r I.pM I.C e o.toFinset x.1 := by
          intro o ho hunif x hx
          have h := hthm3 n I.C hn hC I.r hr o.toFinset o ho e he_pos x hx
          exact ⟨h.1, h.2.1, h.2.2 wts' hwts'_pos hunif I.pM hM⟩
        set C_setup : ℕ :=
          1 + 2 + 1 + n * 3 + n * 3 + 4 + n * 9 + n * (1 + (K + 3)) + n * 3 +
          (K + 1) * (1 + 2 * (n + 1) * (n + 1) + (K + 1 + 2))
        have hC1_ge_b4 : 200000 * c_est + 1000 ≤ C1 := by
          have hmax : c_dp + 200000 * c_est + 1000 ≤ C1 := le_max_right _ _
          linarith only [hmax, hc_dp]
        -- Suffix starting from `fams`
        have hps_from_fams : ProbSpec (do
            let fams ← foldP ords (fun (acc : List (List (Fin n → ℕ))) o => do
              let F ← family I.r o I.C e
              opn (acc.length + 1) (acc ++ [F])) []
            let N ← foldP fams (fun acc F => opn (F.length + 2) (acc * F.length)) 1
            let δh ← opn 1 (δ / N)
            let best ← foldProd fams (fun (best : (Fin n → ℕ) × Option ℝ) Vs => do
              let cand ← opn (2 * (n + 1) * (Vs.length + 1))
                ((ords.zip Vs).foldl (fun U p => swap p.1.toFinset U p.2) 0)
              let fits ← opn (2 * n + 2) (decide (∑ i, cand i ≤ I.C))
              if fits then do
                let est ← estimate wts' I.r I.pM cand e δh
                opn 2 (match best.2 with
                  | none => (cand, some est)
                  | some b => if b < est then (cand, some est) else best)
              else pure best) (0, none)
            pure best.1)
          (fun U => (1 - ε) * opt I ≤ expR I.wts I.r I.pM U)
          (fun U c => norm1 U ≤ I.C ∧
            (C_setup : ℝ) + (c : ℝ) ≤
              C1 * δ⁻¹ * LM I.pM * ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3))
          (ENNReal.ofReal δ) := by
          have hfams_ps := ProbSpec_foldP_fams I wts' e c₁_3 c₂_3 he_pos hc1_3 hfam_thm3 ords []
            hords_props.1
          refine ProbSpec_bind0 hfams_ps
            (Supp₂ := fun _ c₁ U c₂ => norm1 U ≤ I.C ∧
              (C_setup : ℝ) + ((c₁ : ℝ) + (c₂ : ℝ)) ≤
                C1 * δ⁻¹ * LM I.pM * ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3))
            (fun fams c₁ hfams => ?_)
            (fun _ c₁ U c₂ _ ⟨hnorm, htot⟩ => ⟨hnorm, by rw [Nat.cast_add c₁ c₂]; exact htot⟩)
          rcases hfams with ⟨suf, hsuf_eq, hfa, hc_fams⟩
          have hfams_eq : suf = fams := by simpa using hsuf_eq.symm
          rw [hfams_eq] at hfa
          rcases htail fams hfa with ⟨hsuf_ne, hN_ge1, hN_le, hfp_ps⟩
          set N_val := (fams.map List.length).prod
          have hN_ps : ProbSpec (foldP fams (fun acc F => opn (F.length + 2) (acc * F.length)) 1)
              (fun _ => True)
              (fun N' c => N' = N_val ∧ c ≤ ords.length * (1 + (N_val + 2))) 0 := by
            refine ProbSpec_weaken (ProbSpec_foldP_det fams _ (fun acc F => acc * F.length) (N_val + 2) 1
              fun acc F hF => ProbSpec_opn trivial ⟨rfl, by
                have hF_le_N : F.length ≤ N_val := mem_le_prod_list (fams.map List.length)
                  (fun x hx => by rcases List.mem_map.1 hx with ⟨G, hG, rfl⟩; exact hsuf_ne G hG)
                  F.length (List.mem_map.2 ⟨F, hF, rfl⟩)
                omega⟩) (fun _ _ _ h => h) ?_ le_rfl
            intro N' c ⟨hN', hc⟩
            rw [foldl_mul_len, one_mul] at hN'
            rw [hfa.length_eq.symm] at hc
            exact ⟨hN', hc⟩
          refine ProbSpec_bind0 hN_ps
            (Supp₂ := fun _ _ U c₃ => norm1 U ≤ I.C ∧
              (c₃ : ℝ) ≤ 1 + (N_val : ℝ) * ((ords.length : ℝ) +
                ((2 * (n + 1) * (ords.length + 1) + (2 * n + 2) + 2 : ℕ) : ℝ) +
                c_est * (LM I.pM * (3 * (M : ℝ))) *
                  (1 + ((2 * (M : ℝ)) * I.wts.Delta / (ε₀ * e)) ^ 2) *
                  (3 * (N_val : ℝ) * δ⁻¹)))
            (fun N' _ hN' => ?_)
            (fun _ c₂ U c₃ ⟨_, hc₂⟩ ⟨hnorm, hc₃⟩ => by
              refine ⟨hnorm, ?_⟩
              have hbound := branch4_cost_bound n I.C K ords.length N_val ε δ I.wts.Delta (LM I.pM)
                c_est c₁_3 c₂_3 A C1 C2 hn hC hM2 hK_ge1 hords_props.2.2.2.2 hords_props.2.2.2.1 hN_ge1
                hε hbig hδ0 hδ1 hwb.2.2.2.2.2.1 hLM.2.2 hc_est hc1_3 hc2_3 hA_pos hC1_ge_b4 rfl
                hK_le hF_bound_le hN_le
              have hbound' : (C_setup : ℝ) +
                  (ords.length : ℝ) * (1 + c₁_3 * ((n * I.C : ℕ) : ℝ) ^ (c₂_3 / e ^ 2) + ((ords.length + 1 : ℕ) : ℝ)) +
                  ((ords.length * (1 + (N_val + 2)) + 1 : ℕ) : ℝ) +
                  (N_val : ℝ) * ((ords.length : ℝ) + ((2 * (n + 1) * (ords.length + 1) + (2 * n + 2) + 2 : ℕ) : ℝ) +
                    c_est * (LM I.pM * (3 * (M : ℝ))) *
                      (1 + ((2 * (M : ℝ)) * I.wts.Delta / (ε₀ * e)) ^ 2) * (3 * (N_val : ℝ) * δ⁻¹)) ≤
                  C1 * δ⁻¹ * LM I.pM * ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3) := hbound
              have hc₂R : (c₂ : ℝ) + 1 ≤ ((ords.length * (1 + (N_val + 2)) + 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : c₂ + 1 ≤ ords.length * (1 + (N_val + 2)) + 1)
              simp only [List.length_nil, zero_add] at hc_fams
              rw [Nat.cast_add c₂ c₃]
              linarith only [hbound', hc_fams, hc₂R, hc₃])
          rw [hN'.1]
          refine ProbSpec_opn_bind (k := 1) (a := δ / N_val)
            (Supp₁ := fun U c => norm1 U ≤ I.C ∧
              (c : ℝ) ≤ (N_val : ℝ) * ((ords.length : ℝ) +
                ((2 * (n + 1) * (ords.length + 1) + (2 * n + 2) + 2 : ℕ) : ℝ) +
                c_est * (LM I.pM * (3 * (M : ℝ))) *
                  (1 + ((2 * (M : ℝ)) * I.wts.Delta / (ε₀ * e)) ^ 2) *
                  (3 * (N_val : ℝ) * δ⁻¹)))
            (ProbSpec_map_pure hfp_ps (f := Prod.fst) (fun _ _ h => h))
            (fun U c ⟨hnorm, hc⟩ => ⟨hnorm, by
              rw [Nat.cast_add 1 c, Nat.cast_one]; linarith only [hc]⟩)
        -- Chain the deterministic setup before `fams`
        have hps_all : ProbSpec (ptas I ε δ)
            (fun U => (1 - ε) * opt I ≤ expR I.wts I.r I.pM U)
            (fun U c => norm1 U ≤ I.C ∧
              (0 : ℝ) + (c : ℝ) ≤ C1 * δ⁻¹ * LM I.pM * ((n * I.C : ℕ) : ℝ) ^ (C2 * (1 + Real.log I.wts.Delta) / ε ^ 3))
            (ENNReal.ofReal δ) := by
          unfold ptas
          have hbig_f : decide (1 ≤ ε) = false := by simp [not_le.2 hbig]
          have htiny_f : decide (n * I.C ≤ 1) = false := by simp [show ¬n * I.C ≤ 1 from htiny]
          have hdp_f : decide (I.wts.wmax ≤ ε / 5 * I.wts.w0 / n) = false := by
            simp [not_le.2 (show ε / 5 * I.wts.w0 / n < I.wts.wmax from hdp_reg)]
          refine ProbSpec_opn_add ?_
          simp only [hbig_f, Bool.false_eq_true, ↓reduceIte]
          refine ProbSpec_opn_add ?_
          simp only [htiny_f, Bool.false_eq_true, ↓reduceIte]
          refine ProbSpec_opn_add ?_
          have hwm_ps : ProbSpec (foldP (List.finRange n) (fun acc i => opn 2 (max acc (I.wts.w i))) 0)
              (fun _ => True) (fun res c => res = I.wts.wmax ∧ c ≤ n * 3) 0 := by
            refine ProbSpec_weaken (ProbSpec_foldP_det (List.finRange n) _ (fun acc i => max acc (I.wts.w i)) 2 0
              (fun acc i _ => ProbSpec_opn trivial ⟨rfl, le_rfl⟩)) (fun _ _ _ h => h) ?_ le_rfl
            intro res c ⟨h1, h2⟩
            exact ⟨by rw [h1, hwmax_fold], by simpa [List.length_finRange] using h2⟩
          refine ProbSpec_bind0_add hwm_ps ?_
          have hwmn_ps : ProbSpec (foldP (List.finRange n) (fun acc i => opn 2 (min acc (I.wts.w i))) I.wts.wmax)
              (fun _ => True) (fun res c => res = I.wts.wmin ∧ c ≤ n * 3) 0 := by
            refine ProbSpec_weaken (ProbSpec_foldP_det (List.finRange n) _ (fun acc i => min acc (I.wts.w i)) 2 I.wts.wmax
              (fun acc i _ => ProbSpec_opn trivial ⟨rfl, le_rfl⟩)) (fun _ _ _ h => h) ?_ le_rfl
            intro res c ⟨h1, h2⟩
            exact ⟨by rw [h1, hwmin_fold], by simpa [List.length_finRange] using h2⟩
          refine ProbSpec_bind0_add hwmn_ps ?_
          refine ProbSpec_opn_add ?_
          simp only [hdp_f, Bool.false_eq_true, ↓reduceIte]
          have hkcl_ps : ProbSpec (foldP (List.finRange n)
              (fun acc i => opn 8 (Function.update acc i (kcl i))) (fun _ => 0))
              (fun _ => True) (fun res c => res = kcl ∧ c ≤ n * 9) 0 := by
            refine ProbSpec_weaken (ProbSpec_foldP_det (List.finRange n) _ (fun acc i => Function.update acc i (kcl i)) 8 (fun _ => 0)
              (fun acc i _ => ProbSpec_opn trivial ⟨rfl, le_rfl⟩)) (fun _ _ _ h => h) ?_ le_rfl
            intro res c ⟨h1, h2⟩
            exact ⟨by rw [h1, foldl_update]; funext i; simp, by simpa [List.length_finRange] using h2⟩
          refine ProbSpec_bind0_add hkcl_ps ?_
          have hwd_ps : ProbSpec (foldP (List.finRange n)
              (fun acc i => opn (kcl i + 3) (Function.update acc i (wdown i))) (fun _ => 0))
              (fun _ => True) (fun res c => res = wdown ∧ c ≤ n * (1 + (K + 3))) 0 := by
            refine ProbSpec_weaken (ProbSpec_foldP_det (List.finRange n) _ (fun acc i => Function.update acc i (wdown i)) (K + 3) (fun _ => 0)
              (fun acc i _ => ProbSpec_opn trivial ⟨rfl, by have := hkcl_le_K i; omega⟩)) (fun _ _ _ h => h) ?_ le_rfl
            intro res c ⟨h1, h2⟩
            exact ⟨by rw [h1, foldl_update]; funext i; simp, by simpa [List.length_finRange] using h2⟩
          refine ProbSpec_bind0_add hwd_ps ?_
          have hK_ps : ProbSpec (foldP (List.finRange n) (fun acc i => opn 2 (max acc (kcl i))) 0)
              (fun _ => True) (fun res c => res = K ∧ c ≤ n * 3) 0 := by
            refine ProbSpec_weaken (ProbSpec_foldP_det (List.finRange n) _ (fun acc i => max acc (kcl i)) 2 0
              (fun acc i _ => ProbSpec_opn trivial ⟨rfl, le_rfl⟩)) (fun _ _ _ h => h) ?_ le_rfl
            intro res c ⟨h1, h2⟩
            exact ⟨h1, by simpa [List.length_finRange] using h2⟩
          refine ProbSpec_bind0_add hK_ps ?_
          have hords_ps : ProbSpec (foldP (List.range (K + 1)) (fun acc k => do
                let o ← opn (2 * (n + 1) * (n + 1)) (classOrder I.r kcl k)
                opn (acc.length + 2) (if o = [] then acc else acc ++ [o])) [])
              (fun _ => True) (fun res c => res = ords ∧ c ≤ (K + 1) * (1 + 2 * (n + 1) * (n + 1) + (K + 1 + 2))) 0 := by
            refine ProbSpec_weaken (ProbSpec_foldP_ords I.r kcl (List.range (K + 1)) []) (fun _ _ _ h => h) ?_ le_rfl
            intro res c ⟨h1, h2⟩
            exact ⟨by simpa [ords] using h1, by simpa [List.length_range] using h2⟩
          refine ProbSpec_bind0_add hords_ps ?_
          refine ProbSpec_weaken hps_from_fams (fun _ _ _ hG => hG) ?_ le_rfl
          intro U c ⟨hnorm, htot⟩
          refine ⟨hnorm, ?_⟩
          have hsetup_eq : (C_setup : ℝ) =
              0 + ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + ((n * 3 : ℕ) : ℝ) + ((n * 3 : ℕ) : ℝ) +
              ((4 : ℕ) : ℝ) + ((n * 9 : ℕ) : ℝ) + ((n * (1 + (K + 3)) : ℕ) : ℝ) + ((n * 3 : ℕ) : ℝ) +
              (((K + 1) * (1 + 2 * (n + 1) * (n + 1) + (K + 1 + 2)) : ℕ) : ℝ) := by
            dsimp [C_setup]; push_cast; ring
          rw [← hsetup_eq]
          exact htot
        rcases hps_all 0 with ⟨hsupp, hfail⟩
        exact ⟨pmf_ge_of_compl_le _ _ δ (le_of_lt hδ0) hfail, fun x hx => by
          have ⟨h1, h2⟩ := (hsupp x hx).2
          refine ⟨h1, ?_⟩
          simpa only [zero_add, Nat.sub_zero] using h2⟩
