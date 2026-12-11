-- Prove2me | solution 1 for Mata2024.Bridges.rawSwitchObservation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:33.877157+00:00
-- url     : https://prove2.me/submissions/6fba9653-6cd5-4a55-ab06-9c86a0174c6a

import Theorems.hex_c9.hex_23.Thm_Mata2024_Bridges_measurableDisjointCountableSelector
import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {E : Type} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (hE : ∀ A : Set E, MeasurableSet A) (i : E) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let state (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
    let hold (p : U) (n : ℕ) := (p.1 n).2
    let drv (p : U) (n : ℕ) := p.2.1 (n,state p n)
    let mark (p : U) (n : ℕ) :=
      if h : state p n ≠ state p (n+1) then p.2.2 ⟨(n,state p n,state p (n+1)),h⟩ else 0
    let τ (p : U) (n : ℕ) := ∑ k ∈ Finset.range n,hold p k
    ∃ V : ℝ≥0×U→ℝ×E, Measurable V ∧
      ∀ p : U, (∀ n t, ContinuousWithinAt (drv p n) (Ici t) t) →
        ∀ (t : ℝ≥0) (n : ℕ), τ p n ≤ t → t < τ p (n+1) →
          V (t,p) = ((∑ k ∈ Finset.range n,(drv p k (hold p k)+mark p k))+drv p n (t-τ p n),state p n) := by
  dsimp only
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let state (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
  let hold (p : U) (n : ℕ) := (p.1 n).2
  let drv (p : U) (n : ℕ) := p.2.1 (n,state p n)
  let mark (p : U) (n : ℕ) :=
    if h : state p n ≠ state p (n+1) then p.2.2 ⟨(n,state p n,state p (n+1)),h⟩ else 0
  let τ (p : U) (n : ℕ) := ∑ k ∈ Finset.range n,hold p k
  haveI : MeasurableSingletonClass E := ⟨fun a => hE {a}⟩
  have hmS (n : ℕ) : Measurable (fun p : U => state p n) := by
    cases n with
    | zero => exact measurable_const
    | succ n =>
      have hm : Measurable (fun p : U => p.1 n) := (measurable_pi_apply n).comp measurable_fst
      exact measurable_fst.comp hm
  have hmH (n : ℕ) : Measurable (fun p : U => hold p n) :=
    measurable_snd.comp ((measurable_pi_apply n).comp measurable_fst)
  have hmD (n : ℕ) : Measurable (fun p : U => drv p n) := by
    let g (z : E×U) := z.2.2.1 (n,z.1)
    have hm : Measurable g := measurable_from_prod_countable_right
      (fun e => (measurable_pi_apply (n,e)).comp (measurable_fst.comp measurable_snd))
    exact hm.comp ((hmS n).prodMk measurable_id)
  have hmM (n : ℕ) : Measurable (fun p : U => mark p n) := by
    let g (z : (E×E)×U) :=
      if h : z.1.1 ≠ z.1.2 then z.2.2.2 ⟨(n,z.1.1,z.1.2),h⟩ else 0
    have hm : Measurable g := by
      apply measurable_from_prod_countable_right
      intro e
      by_cases h : e.1 ≠ e.2
      · simpa only [g,dif_pos h,Function.comp_def] using ((measurable_pi_apply (⟨(n,e.1,e.2),h⟩ : A)).comp
          (measurable_snd.comp measurable_snd : Measurable (fun p : U => p.2.2)))
      · simpa only [g,dif_neg h] using (measurable_const (a:=(0:ℝ)))
    exact hm.comp (((hmS n).prodMk (hmS (n+1))).prodMk measurable_id)
  have hmτ (n : ℕ) : Measurable (fun p : U => τ p n) :=
    Finset.measurable_sum _ fun k _ => hmH k
  have hτ (p : U) : Monotone (τ p) := by
    intro n m hnm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnm) (fun _ _ _ => bot_le)
  let B (n : ℕ) : Set (ℝ≥0×U) := {z | τ z.2 n ≤ z.1 ∧ z.1 < τ z.2 (n+1)}
  have hmB (n : ℕ) : MeasurableSet (B n) := by
    have hmT : Measurable (fun z : ℝ≥0×U => z.1) := measurable_fst
    have hm₁ : Measurable (fun z : ℝ≥0×U => τ z.2 n) := (hmτ n).comp measurable_snd
    have hm₂ : Measurable (fun z : ℝ≥0×U => τ z.2 (n+1)) := (hmτ (n+1)).comp measurable_snd
    have H₁ : MeasurableSet {z : ℝ≥0×U | τ z.2 n ≤ z.1} := measurableSet_le hm₁ hmT
    have H₂ : MeasurableSet {z : ℝ≥0×U | z.1 < τ z.2 (n+1)} := measurableSet_lt hmT hm₂
    exact H₁.inter H₂
  have hB : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro z hn hm
    rcases lt_or_gt_of_ne hnm with h | h
    · exact hn.2.not_ge ((hτ z.2 (Nat.succ_le_of_lt h)).trans hm.1)
    · exact hm.2.not_ge ((hτ z.2 (Nat.succ_le_of_lt h)).trans hn.1)
  obtain ⟨I,hmI,hI⟩ := Mata2024.Bridges.measurableDisjointCountableSelector B hmB hB
  obtain ⟨W,hmW,hW⟩ := Mata2024.Bridges.rawPathEvaluation
  let F (z : ℕ×(ℝ≥0×U)) :=
    ((∑ k ∈ Finset.range z.1,(W (hold z.2.2 k,drv z.2.2 k)+mark z.2.2 k)) +
      W (z.2.1-τ z.2.2 z.1,drv z.2.2 z.1),state z.2.2 z.1)
  have hmF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro n
    have hm₁ : Measurable (fun p : U => ∑ k ∈ Finset.range n,(W (hold p k,drv p k)+mark p k)) :=
      Finset.measurable_sum _ (fun k _ => (hmW.comp ((hmH k).prodMk (hmD k))).add (hmM k))
    have hm₂ : Measurable (fun z : ℝ≥0×U => W (z.1-τ z.2 n,drv z.2 n)) :=
      hmW.comp ((measurable_fst.sub ((hmτ n).comp measurable_snd)).prodMk ((hmD n).comp measurable_snd))
    exact ((hm₁.comp measurable_snd).add hm₂).prodMk ((hmS n).comp measurable_snd)
  let V (z : ℝ≥0×U) := F (I z,z)
  refine ⟨V,hmF.comp (hmI.prodMk measurable_id),?_⟩
  intro p hCd t n hn hₙ
  have hidx : I (t,p) = n := hI (t,p) n ⟨hn,hₙ⟩
  have E (k : ℕ) (s : ℝ≥0) : W (s,drv p k) = drv p k s := hW (drv p k) (hCd k) s
  simp only [V,F,hidx]
  simp_rw [E]
  rfl
