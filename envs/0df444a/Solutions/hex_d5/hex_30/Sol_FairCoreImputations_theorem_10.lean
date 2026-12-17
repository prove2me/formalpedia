-- Prove2me | solution 1 for FairCoreImputations.theorem_10
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:33:09.210483+00:00
-- url     : https://prove2.me/submissions/2796610f-cb34-4741-a582-2285d8f07811

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm
import Theorems.hex_c4.hex_ad.Thm_AssignmentGame_CoreLP_core_eq_dual_optimal
import Theorems.hex_aa.hex_5f.Thm_AssignmentGame_CoreLP_coalition_rational_of_dual_feasible

open Finset AssignmentGame.CoreLP FairCoreImputations

namespace FCID8

section general
variable {U V : Type*} [Fintype U] [Fintype V]

lemma mem_core_of (a : U → V → ℝ) (ha : ∀ i j, 0 ≤ a i j) (p : (U → ℝ) × (V → ℝ))
    (hp : DualFeasible a p) (htot : ∑ i, p.1 i + ∑ j, p.2 j = worth a univ univ) : p ∈ core a :=
  ⟨htot, fun A B => coalition_rational_of_dual_feasible a ha p hp A B⟩

lemma mem_edges (a : U → V → ℝ) (e : U × V) : e ∈ edges a ↔ 0 < a e.1 e.2 := by
  simp [edges]

lemma essential_of_pos (a : U → V → ℝ) (ha : ∀ i j, 0 ≤ a i j) (p : (U → ℝ) × (V → ℝ))
    (hp : DualFeasible a p) (htot : ∑ i, p.1 i + ∑ j, p.2 j = worth a univ univ)
    (x : U ⊕ V) (hx : 0 < profit p x) : IsEssential a x := by
  classical
  intro P hP
  obtain ⟨hPm, -, hPw⟩ := hP
  by_contra hnc
  have hcov : ∀ e ∈ P, x ≠ Sum.inl e.1 ∧ x ≠ Sum.inr e.2 := by
    intro e he
    exact ⟨fun h => hnc ⟨e, he, Or.inl h⟩, fun h => hnc ⟨e, he, Or.inr h⟩⟩
  cases x with
  | inl i =>
    have hm : P ∈ matchings (univ.erase i) (univ : Finset V) := by
      simp only [matchings, Finset.mem_filter, Finset.mem_powerset]
      have hsub : P ⊆ (univ.erase i) ×ˢ (univ : Finset V) := by
        intro e he
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
        intro h; exact (hcov e he).1 (by rw [h])
      exact ⟨hsub, hsub, hPm.2.1, hPm.2.2⟩
    have h1 : weight a P ≤ worth a (univ.erase i) univ :=
      Finset.le_sup' (fun P : Finset (U × V) => ∑ p ∈ P, a p.1 p.2) hm
    have h2 := coalition_rational_of_dual_feasible a ha p hp (univ.erase i) univ
    have h3 := Finset.sum_erase_add (univ : Finset U) p.1 (Finset.mem_univ i)
    simp only [profit, Sum.elim_inl] at hx
    linarith
  | inr j =>
    have hm : P ∈ matchings (univ : Finset U) (univ.erase j) := by
      simp only [matchings, Finset.mem_filter, Finset.mem_powerset]
      have hsub : P ⊆ (univ : Finset U) ×ˢ (univ.erase j) := by
        intro e he
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        intro h; exact (hcov e he).2 (by rw [h])
      exact ⟨hsub, hsub, hPm.2.1, hPm.2.2⟩
    have h1 : weight a P ≤ worth a univ (univ.erase j) :=
      Finset.le_sup' (fun P : Finset (U × V) => ∑ p ∈ P, a p.1 p.2) hm
    have h2 := coalition_rational_of_dual_feasible a ha p hp univ (univ.erase j)
    have h3 := Finset.sum_erase_add (univ : Finset V) p.2 (Finset.mem_univ j)
    simp only [profit, Sum.elim_inr] at hx
    linarith

end general

/-! ### The instance: `u₀v₀ = u₀v₁ = u₁v₀ = 4`, `u₁v₁` absent. -/

def a2 : Fin 2 → Fin 2 → ℝ := ![![4, 4], ![4, 0]]

lemma a2_nonneg : ∀ i j, 0 ≤ a2 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [a2]

def p44 : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![4, 4], ![0, 0])
def q22 : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![2, 2], ![2, 2])

lemma df_p44 : DualFeasible a2 p44 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [p44]
  · intro j; fin_cases j <;> simp [p44]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [p44, a2]

lemma df_q22 : DualFeasible a2 q22 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [q22]
  · intro j; fin_cases j <;> simp [q22]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [q22, a2] <;> norm_num

lemma tot_p44 : ∑ i, p44.1 i + ∑ j, p44.2 j = 8 := by
  simp [p44, Fin.sum_univ_two]; norm_num

lemma tot_q22 : ∑ i, q22.1 i + ∑ j, q22.2 j = 8 := by
  simp [q22, Fin.sum_univ_two]; norm_num

def Pst : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
def E3 : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 0)}

lemma Pst_match : IsMatching (univ : Finset (Fin 2)) (univ : Finset (Fin 2)) Pst := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold Pst <;> decide

lemma Pst_weight : ∑ p ∈ Pst, a2 p.1 p.2 = 8 := by
  simp [Pst, a2]; norm_num

lemma worth_eq : worth a2 univ univ = 8 := by
  apply le_antisymm
  · have := coalition_rational_of_dual_feasible a2 a2_nonneg p44 df_p44 univ univ
    rw [tot_p44] at this; exact this
  · rw [← Pst_weight]
    unfold worth
    have hm : Pst ∈ matchings (univ : Finset (Fin 2)) (univ : Finset (Fin 2)) := by
      simp only [matchings, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, Pst_match⟩
    exact Finset.le_sup' (fun P : Finset (Fin 2 × Fin 2) => ∑ p ∈ P, a2 p.1 p.2) hm

lemma p44_core : p44 ∈ core a2 := mem_core_of _ a2_nonneg _ df_p44 (by rw [tot_p44, worth_eq])
lemma q22_core : q22 ∈ core a2 := mem_core_of _ a2_nonneg _ df_q22 (by rw [tot_q22, worth_eq])

lemma edges_eq : edges a2 = E3 := by
  ext ⟨i, j⟩
  rw [mem_edges]
  fin_cases i <;> fin_cases j <;> simp [a2, E3]

lemma Pst_max : IsMaxWeightMatching a2 Pst :=
  ⟨Pst_match, by rw [edges_eq]; unfold Pst E3; decide, by rw [worth_eq]; exact Pst_weight⟩

lemma matching_E3' : ∀ P ∈ E3.powerset, (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) →
    (∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) → (0, 0) ∈ P → P = {(0, 0)} := by
  intro P hP h1 h2 h0
  rw [Finset.mem_powerset] at hP
  have n01 : ((0 : Fin 2), (1 : Fin 2)) ∉ P := fun h => absurd (h1 _ h _ h0 rfl) (by decide)
  have n10 : ((1 : Fin 2), (0 : Fin 2)) ∉ P := fun h => absurd (h2 _ h _ h0 rfl) (by decide)
  ext e
  constructor
  · intro he
    rcases (by simpa [E3] using hP he : e = (0, 0) ∨ e = (0, 1) ∨ e = (1, 0)) with rfl | rfl | rfl
    · simp
    · exact absurd he n01
    · exact absurd he n10
  · intro he; rw [Finset.mem_singleton] at he; rw [he]; exact h0

lemma matching_E3 : ∀ P ∈ E3.powerset, IsMatching (univ : Finset (Fin 2)) (univ : Finset (Fin 2)) P →
    (0, 0) ∈ P → P = {(0, 0)} := fun P hP hm h0 => matching_E3' P hP hm.2.1 hm.2.2 h0

lemma tight_eq : tightCore a2 = Pst := by
  ext e
  simp only [tightCore, Finset.mem_filter]
  constructor
  · rintro ⟨he, P, hP, heP⟩
    rw [edges_eq] at he
    have hPE : P ⊆ E3 := edges_eq ▸ hP.2.1
    by_cases h00 : e = (0, 0)
    · subst h00
      have := matching_E3 P (Finset.mem_powerset.2 hPE) hP.1 heP
      have hw := hP.2.2
      rw [worth_eq, this] at hw
      simp [weight, a2] at hw
    · rcases (by simpa [E3] using he : e = (0, 0) ∨ e = (0, 1) ∨ e = (1, 0)) with rfl | rfl | rfl
      · exact absurd rfl h00
      · simp [Pst]
      · simp [Pst]
  · intro h
    refine ⟨?_, Pst, Pst_max, h⟩
    rw [edges_eq]; exact (by unfold Pst E3; decide : Pst ⊆ E3) h

lemma all_ess (x : Fin 2 ⊕ Fin 2) : IsEssential a2 x := by
  apply essential_of_pos a2 a2_nonneg q22 df_q22 (by rw [tot_q22, worth_eq])
  rcases x with i | j
  · fin_cases i <;> simp [profit, q22]
  · fin_cases j <;> simp [profit, q22]

/-! ### components of `H₀` -/

def CA : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 1}

lemma adj_iff (T : Finset (Fin 2 × Fin 2)) (x y : Fin 2 ⊕ Fin 2) : (graphOf T).Adj x y ↔
    x ≠ y ∧ ((∃ e ∈ T, x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨
      (∃ e ∈ T, y = Sum.inl e.1 ∧ x = Sum.inr e.2)) := by
  simp only [graphOf, SimpleGraph.fromRel_adj]

lemma adj_CA : ∀ x y : Fin 2 ⊕ Fin 2, (x ≠ y ∧ ((∃ e ∈ Pst, x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨
      (∃ e ∈ Pst, y = Sum.inl e.1 ∧ x = Sum.inr e.2))) → (x ∈ CA ↔ y ∈ CA) := by
  unfold Pst CA; decide

lemma reach_CA {x y : Fin 2 ⊕ Fin 2} (h : (graphOf Pst).Reachable x y) : (x ∈ CA ↔ y ∈ CA) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (adj_CA _ _ ((adj_iff _ _ _).1 hadj)).trans ih

lemma r01 : (graphOf Pst).Reachable (Sum.inl 0) (Sum.inr 1) :=
  ((adj_iff _ _ _).2 (by unfold Pst; decide)).reachable
lemma r10 : (graphOf Pst).Reachable (Sum.inl 1) (Sum.inr 0) :=
  ((adj_iff _ _ _).2 (by unfold Pst; decide)).reachable

lemma comp_eq (x : Fin 2 ⊕ Fin 2) : compOf Pst x = {y | (x ∈ CA ↔ y ∈ CA)} := by
  ext y
  simp only [compOf, Set.mem_setOf_eq]
  constructor
  · exact reach_CA
  · intro h
    have key : ∀ z : Fin 2 ⊕ Fin 2, (z ∈ CA → (graphOf Pst).Reachable (Sum.inl 0) z) ∧
        (z ∉ CA → (graphOf Pst).Reachable (Sum.inl 1) z) := by
      intro z
      rcases z with i | j
      · fin_cases i
        · exact ⟨fun _ => SimpleGraph.Reachable.refl _, fun h => absurd (by unfold CA; decide) h⟩
        · exact ⟨fun h => absurd h (by unfold CA; decide), fun _ => SimpleGraph.Reachable.refl _⟩
      · fin_cases j
        · exact ⟨fun h => absurd h (by unfold CA; decide), fun _ => r10⟩
        · exact ⟨fun _ => r01, fun h => absurd (by unfold CA; decide) h⟩
    by_cases hx : x ∈ CA
    · exact ((key x).1 hx).symm.trans ((key y).1 (h.1 hx))
    · exact ((key x).2 hx).symm.trans ((key y).2 (fun hy => hx (h.2 hy)))

lemma h0_eq (x : Fin 2 ⊕ Fin 2) : h0Component a2 x = {y | (x ∈ CA ↔ y ∈ CA)} := by
  unfold h0Component; rw [tight_eq, comp_eq]

lemma all_fund (x : Fin 2 ⊕ Fin 2) : IsFundamentalComponent a2 (h0Component a2 x) := by
  intro hu
  rw [h0_eq] at hu
  by_cases hx : x ∈ CA
  · have := hu p44 p44_core q22 q22_core (Sum.inl 0) (by simp [hx]; unfold CA; decide)
    simp [profit, p44, q22] at this
  · have := hu p44 p44_core q22 q22_core (Sum.inl 1) (by simp [hx]; unfold CA; decide)
    simp [profit, p44, q22] at this


/-! ### the run (both directions) -/

def c0 : Dir → ℝ
  | .up => 0
  | .down => 4

noncomputable def S0 (d : Dir) : AlgState (Fin 2) (Fin 2) := ⟨p44, c0 d, tightCore a2, fun _ => .bin, ∅⟩

lemma S0_comp (d : Dir) (x : Fin 2 ⊕ Fin 2) : (S0 d).comp x = {y | (x ∈ CA ↔ y ∈ CA)} := by
  unfold AlgState.comp S0; simp only; rw [tight_eq, comp_eq]

lemma inl0_CA : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ∈ CA := by unfold CA; decide
lemma inl1_CA : (Sum.inl 1 : Fin 2 ⊕ Fin 2) ∉ CA := by unfold CA; decide

lemma CA_cases {y : Fin 2 ⊕ Fin 2} (hy : y ∈ CA) : y = Sum.inl 0 ∨ y = Sum.inr 1 := by
  simpa [CA] using hy
lemma CB_cases {y : Fin 2 ⊕ Fin 2} (hy : y ∉ CA) : y = Sum.inl 1 ∨ y = Sum.inr 0 := by
  rcases y with i | j
  · fin_cases i
    · exact absurd inl0_CA hy
    · simp
  · fin_cases j
    · simp
    · exact absurd (by unfold CA; decide) hy

lemma ext_A (d : Dir) : IsExtremeValue d a2 p44 {y | ((Sum.inl 0 : Fin 2 ⊕ Fin 2) ∈ CA ↔ y ∈ CA)} (c0 d) := by
  cases d
  · refine ⟨⟨Sum.inr 1, by simp [inl0_CA]; unfold CA; decide, all_ess _, by simp [profit, p44, c0]⟩, ?_⟩
    intro y hy _
    simp only [Set.mem_setOf_eq, inl0_CA, true_iff] at hy
    rcases CA_cases hy with rfl | rfl <;> simp [Dir.sgn, profit, p44, c0]
  · refine ⟨⟨Sum.inl 0, by simp [inl0_CA], all_ess _, by simp [profit, p44, c0]⟩, ?_⟩
    intro y hy _
    simp only [Set.mem_setOf_eq, inl0_CA, true_iff] at hy
    rcases CA_cases hy with rfl | rfl <;> simp [Dir.sgn, profit, p44, c0]

lemma ext_B (d : Dir) : IsExtremeValue d a2 p44 {y | ((Sum.inl 1 : Fin 2 ⊕ Fin 2) ∈ CA ↔ y ∈ CA)} (c0 d) := by
  cases d
  · refine ⟨⟨Sum.inr 0, by simp [inl1_CA]; unfold CA; decide, all_ess _, by simp [profit, p44, c0]⟩, ?_⟩
    intro y hy _
    simp only [Set.mem_setOf_eq, inl1_CA, false_iff] at hy
    rcases CB_cases hy with rfl | rfl <;> simp [Dir.sgn, profit, p44, c0]
  · refine ⟨⟨Sum.inl 1, by simp [inl1_CA], all_ess _, by simp [profit, p44, c0]⟩, ?_⟩
    intro y hy _
    simp only [Set.mem_setOf_eq, inl1_CA, false_iff] at hy
    rcases CB_cases hy with rfl | rfl <;> simp [Dir.sgn, profit, p44, c0]

lemma S0_init (d : Dir) : IsInitial d a2 (S0 d) := by
  refine ⟨p44_core, ⟨?_, ?_⟩, rfl, rfl, fun x => ⟨fun _ => rfl, fun h => absurd (all_fund x) h⟩⟩
  · cases d
    · exact ⟨Sum.inr 0, Set.mem_univ _, all_ess _, by simp [S0, profit, p44, c0]⟩
    · exact ⟨Sum.inl 0, Set.mem_univ _, all_ess _, by simp [S0, profit, p44, c0]⟩
  · intro y _ _
    cases d <;> rcases y with i | i <;> fin_cases i <;> simp [S0, Dir.sgn, profit, p44, c0]

noncomputable def S1 (d : Dir) : AlgState (Fin 2) (Fin 2) := activateComp (S0 d) (Sum.inl 0)
noncomputable def S2 (d : Dir) : AlgState (Fin 2) (Fin 2) := activateComp (S1 d) (Sum.inl 1)

lemma S1_status (d : Dir) (y : Fin 2 ⊕ Fin 2) : (S1 d).status y = if y ∈ CA then .active else .bin := by
  unfold S1 activateComp setStatus
  simp only
  rw [S0_comp]
  by_cases h : y ∈ CA <;> simp [h, inl0_CA, S0]

lemma S1_comp (d : Dir) (x : Fin 2 ⊕ Fin 2) : (S1 d).comp x = {y | (x ∈ CA ↔ y ∈ CA)} :=
  S0_comp d x
lemma S2_comp (d : Dir) (x : Fin 2 ⊕ Fin 2) : (S2 d).comp x = {y | (x ∈ CA ↔ y ∈ CA)} :=
  S0_comp d x

lemma S2_status (d : Dir) (y : Fin 2 ⊕ Fin 2) : (S2 d).status y = .active := by
  unfold S2 activateComp setStatus
  simp only
  rw [S1_comp, S1_status]
  by_cases h : y ∈ CA <;> simp [h, inl1_CA]

lemma S2_pay (d : Dir) : (S2 d).pay = p44 := rfl
lemma S2_T (d : Dir) : (S2 d).T = tightCore a2 := rfl

lemma step01 (d : Dir) (stop : AlgState (Fin 2) (Fin 2) → Prop) : Step d a2 stop (S0 d) (S1 d) := by
  apply Step.activate (S0 d) (Sum.inl 0) rfl
  rw [S0_comp]; exact ext_A d

lemma step12 (d : Dir) (stop : AlgState (Fin 2) (Fin 2) → Prop) : Step d a2 stop (S1 d) (S2 d) := by
  apply Step.activate (S1 d) (Sum.inl 1)
  · rw [S1_status, if_neg inl1_CA]
  · rw [S1_comp]; exact ext_B d

def e00 : Fin 2 × Fin 2 := (0, 0)

/-- the side of `C_A` carrying its extreme value -/
def sideA : Dir → Side
  | .up => .right
  | .down => .left

lemma extOnly_A (d : Dir) : ExtremeOnlyOn d a2 p44 {y | ((Sum.inl 0 : Fin 2 ⊕ Fin 2) ∈ CA ↔ y ∈ CA)} (sideA d) := by
  have hext := ext_A d
  have huniq : ∀ m, IsExtremeValue d a2 p44 {y | ((Sum.inl 0 : Fin 2 ⊕ Fin 2) ∈ CA ↔ y ∈ CA)} m → m = c0 d := by
    rintro m ⟨⟨x, hx, -, hpx⟩, hall⟩
    obtain ⟨⟨x', hx', -, hpx'⟩, hall'⟩ := hext
    have h1 := hall x' hx' (all_ess _)
    have h2 := hall' x hx (all_ess _)
    rw [hpx'] at h1; rw [hpx] at h2
    cases d <;> simp [Dir.sgn] at h1 h2 <;> linarith
  refine ⟨⟨c0 d, hext, ?_⟩, ?_⟩
  · cases d
    · exact ⟨Sum.inr 1, by simp [inl0_CA]; unfold CA; decide, rfl, all_ess _, by simp [profit, p44, c0]⟩
    · exact ⟨Sum.inl 0, by simp [inl0_CA], rfl, all_ess _, by simp [profit, p44, c0]⟩
  · rintro ⟨m, hm, x, hx, hside, -, hpx⟩
    rw [huniq m hm] at hpx
    simp only [Set.mem_setOf_eq, inl0_CA, true_iff] at hx
    cases d <;> rcases CA_cases hx with rfl | rfl <;> simp_all [sideA, Side.opp, sideOf, profit, p44, c0]

lemma legit (d : Dir) : IsLegitimate d a2 (S2 d) e00 (Sum.inl 0) (Sum.inr 0) := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, S2_status d _, all_ess _, ?_, sideA d, ?_, ?_⟩
  · rw [edges_eq]; unfold e00 E3; decide
  · rw [tight_eq]; unfold e00 Pst; decide
  · rw [S2_T, tight_eq]; unfold e00 Pst; decide
  · simp [IsFairlyPaid, S2_pay, p44, a2, e00]
  · rw [S2_comp]; simp [inl0_CA]; unfold CA; decide
  · rw [S2_comp, S2_pay]; exact extOnly_A d
  · cases d <;> rfl

noncomputable def S3 (d : Dir) : AlgState (Fin 2) (Fin 2) := processEdge a2 (S2 d) e00 (Sum.inl 0) (Sum.inr 0)

lemma step23 (d : Dir) (stop : AlgState (Fin 2) (Fin 2) → Prop) : Step d a2 stop (S2 d) (S3 d) :=
  Step.legitimate _ _ _ _ (legit d)

lemma S3_pay (d : Dir) : (S3 d).pay = p44 := by
  unfold S3 processEdge
  rw [S2_status]
  rfl

lemma S3_status (d : Dir) (y : Fin 2 ⊕ Fin 2) : (S3 d).status y = .fullyRepaired := by
  have hy : y ∈ h0Component a2 (Sum.inl 0) ∪ h0Component a2 (Sum.inr 0) := by
    rw [h0_eq, h0_eq]
    by_cases h : y ∈ CA
    · left; simp [h, inl0_CA]
    · right
      have : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ∉ CA := by unfold CA; decide
      simp [h, this]
  unfold S3 processEdge
  rw [S2_status]
  simp only [cleanup, setStatus]
  rw [if_pos]
  apply Set.subset_sInter (fun X hX => hX.1)
  rcases hy with hy | hy
  · exact Or.inl (Or.inl (Or.inr hy))
  · exact Or.inr hy

lemma S3_halted (d : Dir) : Halted (S3 d) := by
  rintro ⟨x, hx⟩
  rw [S3_status] at hx
  rcases hx with h | h <;> cases h

lemma S3_nostep (d : Dir) (stop : AlgState (Fin 2) (Fin 2) → Prop) : ¬ ∃ s', Step d a2 stop (S3 d) s' := by
  rintro ⟨s', h⟩
  cases h with
  | activate x hx _ => rw [S3_status] at hx; cases hx
  | repaired x hx _ => rw [S3_status] at hx; cases hx
  | legitimate e z z' hl => have := hl.2.2.2.2.2.1; rw [S3_status] at this; cases this
  | advance δ hrun _ _ _ _ _ => exact S3_halted d hrun

/-! ### the sorted profit lists -/

lemma ess_filter : (open Classical in (Finset.univ.filter (fun q : Fin 2 ⊕ Fin 2 => IsEssential a2 q))) =
    Finset.univ := by
  classical
  exact Finset.filter_true_of_mem (fun x _ => all_ess x)

lemma univ_map (f : Fin 2 ⊕ Fin 2 → ℝ) : (Finset.univ : Finset (Fin 2 ⊕ Fin 2)).val.map f =
    ↑[f (Sum.inl 0), f (Sum.inl 1), f (Sum.inr 0), f (Sum.inr 1)] := by
  have : (Finset.univ : Finset (Fin 2 ⊕ Fin 2)) = {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} := by decide
  rw [this]
  simp
  rfl

lemma asc_p44 : essentialProfitsAsc a2 p44 = [0, 0, 4, 4] := by
  unfold essentialProfitsAsc
  rw [ess_filter, univ_map]
  have : (↑[profit p44 (Sum.inl 0), profit p44 (Sum.inl 1), profit p44 (Sum.inr 0),
      profit p44 (Sum.inr 1)] : Multiset ℝ) = ↑[(0 : ℝ), 0, 4, 4] := by
    simp [profit, p44]
    exact List.perm_append_comm (l₁ := [(4:ℝ), 4]) (l₂ := [0, 0])
  rw [this, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  simp

lemma asc_q22 : essentialProfitsAsc a2 q22 = [2, 2, 2, 2] := by
  unfold essentialProfitsAsc
  rw [ess_filter, univ_map]
  simp [profit, q22]
  apply List.mergeSort_eq_self
  simp

lemma not_leximin : ¬ IsLeximinCore a2 p44 := by
  rintro ⟨-, h⟩
  apply h q22 q22_core
  rw [asc_p44, asc_q22]
  exact List.Lex.rel (by norm_num)

lemma not_leximax : ¬ IsLeximaxCore a2 p44 := by
  rintro ⟨-, h⟩
  apply h q22 q22_core
  unfold essentialProfitsDesc
  rw [asc_p44, asc_q22]
  exact List.Lex.rel (by norm_num)

end FCID8

open FCID8 in
theorem solution : ¬ ∃ C : ℕ, ∀ (U V : Type) [Fintype U] [Fintype V] (a : U → V → ℝ),
    (∀ i j, 0 ≤ a i j) → ∀ s0 : AlgState U V, IsInitial .down a s0 →
    (¬ ∃ f : ℕ → AlgState U V, f 0 = s0 ∧ ∀ n, LeximaxStep a (f n) (f (n + 1))) ∧
    (∀ s, Relation.ReflTransGen (LeximaxStep a) s0 s → (¬ ∃ s', LeximaxStep a s s') →
      Halted s ∧ IsLeximaxCore a s.pay) ∧
    ∀ (f : ℕ → AlgState U V) (k : ℕ), f 0 = s0 →
      (∀ t < k, LeximaxStep a (f t) (f (t + 1))) →
      runCost a k ≤ C * numEdges a * numVertices U V ^ 3 ∧
      ∀ (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)), (∀ i j, a i j = (aq i j : ℝ)) →
        s0.pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ))) →
        ∀ t ≤ k,
          (∀ x, ∃ q : ℚ, profit (f t).pay x = (q : ℝ) ∧
            bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C) ∧
          ∃ q : ℚ, (f t).clock = (q : ℝ) ∧ bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C := by
  rintro ⟨C, H⟩
  have reach : Relation.ReflTransGen (LeximaxStep a2) (S0 .down) (S3 .down) :=
    ((Relation.ReflTransGen.single (step01 .down _)).tail (step12 .down _)).tail (step23 .down _)
  have h4 := (H (Fin 2) (Fin 2) a2 a2_nonneg (S0 .down) (S0_init .down)).2.1 (S3 .down) reach
    (S3_nostep .down _)
  rw [S3_pay] at h4
  exact not_leximax h4.2
