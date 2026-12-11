-- Prove2me | solution 1 for ArcFlowBPP.lp_bound_without_20_21
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-10T23:43:32.958905+00:00
-- url     : https://prove2.me/submissions/2c8b93a8-ae9c-40e5-ae44-46020af99497

import Mathlib
import Definitions.hex_9f.hex_53.Def_ArcFlowBPP_LabelledGraph
import Definitions.hex_ea.hex_c0.Def_ArcFlowBPP_IsWalk
import Definitions.hex_75.hex_56.Def_ArcFlowBPP_IsAcyclic
import Definitions.hex_ef.hex_14.Def_ArcFlowBPP_IsArcFlowGraph
import Definitions.hex_98.hex_9f.Def_ArcFlowBPP_pattern
import Definitions.hex_21.hex_da.Def_ArcFlowBPP_pathPatterns
import Definitions.hex_d6.hex_73.Def_ArcFlowBPP_RemovalClosed
import Definitions.hex_c4.hex_22.Def_ArcFlowBPP_FlowConservation
import Definitions.hex_a5.hex_47.Def_ArcFlowBPP_labelFlow
import Definitions.hex_c6.hex_42.Def_ArcFlowBPP_ArcFlowFeasible
import Definitions.hex_6c.hex_66.Def_ArcFlowBPP_afLP
import Definitions.hex_20.hex_81.Def_ArcFlowBPP_GGFeasible
import Definitions.hex_60.hex_0d.Def_ArcFlowBPP_coverage
import Definitions.hex_ad.hex_99.Def_ArcFlowBPP_numRolls
import Theorems.hex_9b.hex_f5.Thm_ArcFlowBPP_flow_decomposition
import Theorems.hex_a4.hex_d1.Thm_ArcFlowBPP_exact_cover_of_cover
import Theorems.hex_a5.hex_0c.Thm_ArcFlowBPP_gg_exact_to_af

open ArcFlowBPP

theorem afd3_numRolls_add {m : ℕ} {R : Type*} [AddCommMonoid R] (p : Fin m → ℕ) (c : R)
    (x : (Fin m → ℕ) →₀ R) : numRolls (Finsupp.single p c + x) = c + numRolls x := by
  unfold numRolls
  rw [Finsupp.sum_add_index']
  · rw [Finsupp.sum_single_index rfl]
  · intro _; rfl
  · intro _ _ _; rfl

theorem afd3_coverage_add {m : ℕ} {R : Type*} [Semiring R] (p : Fin m → ℕ) (c : R)
    (x : (Fin m → ℕ) →₀ R) (i : Fin m) :
    coverage (Finsupp.single p c + x) i = (p i : R) * c + coverage x i := by
  unfold coverage
  rw [Finsupp.sum_add_index']
  · rw [Finsupp.sum_single_index (mul_zero _)]
  · intro _; exact mul_zero _
  · intro _ _ _; exact mul_add _ _ _

theorem afd_count_cons_sum {A : Type*} [Fintype A] [DecidableEq A] {R : Type*} [CommRing R]
    (a : A) (π : List A) (P : A → Prop) [DecidablePred P] :
    ∑ b ∈ Finset.univ.filter P, ((a :: π).count b : R) =
      ∑ b ∈ Finset.univ.filter P, (π.count b : R) + if P a then 1 else 0 := by
  have key : ∀ b, ((a :: π).count b : R) = (π.count b : R) + if b = a then 1 else 0 := by
    intro b
    by_cases hb : b = a
    · subst hb; simp [List.count_cons]
    · simp [hb, Ne.symm hb]
  simp only [key, Finset.sum_add_distrib]
  congr 1
  by_cases hP : P a
  · rw [if_pos hP, Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩) h
  · rw [if_neg hP]
    apply Finset.sum_eq_zero
    intro b hb
    have hbP := (Finset.mem_filter.1 hb).2
    have hne : b ≠ a := fun h => hP (h ▸ hbP)
    simp [hne]

theorem afd3_label_count {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] (G : LabelledGraph m V A) (i : Fin m) :
    ∀ π : List A, labelFlow G (fun a => (π.count a : R)) i = (pattern G π i : R)
  | [] => by simp [labelFlow, pattern]
  | a :: π => by
    have h1 := afd_count_cons_sum (R := R) a π (fun b => G.label b = some i)
    have h2 : pattern G (a :: π) i = pattern G π i + if G.label a = some i then 1 else 0 := by
      simp [pattern, List.countP_cons]
    have ih := afd3_label_count (R := R) G i π
    unfold labelFlow at ih ⊢
    rw [h1, h2]
    rw [ih]
    push_cast
    rfl


theorem afd4_coverage_sum {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin m → ℕ))
    (w : ι → ℝ) (i : Fin m) :
    coverage (∑ j ∈ s, Finsupp.single (g j) (w j)) i = ∑ j ∈ s, w j * ((g j i : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coverage]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, afd3_coverage_add, ih]
    ring

theorem afd4_numRolls_sum {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin m → ℕ))
    (w : ι → ℝ) : numRolls (∑ j ∈ s, Finsupp.single (g j) (w j)) = ∑ j ∈ s, w j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numRolls]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, afd3_numRolls_add, ih]

theorem afd4_label_sum {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    (G : LabelledGraph m V A)
    {ι : Type*} (s : Finset ι) (π : ι → List A) (w : ι → ℝ) (i : Fin m) :
    labelFlow G (fun a => ∑ j ∈ s, w j * ((π j).count a : ℝ)) i =
      ∑ j ∈ s, w j * (pattern G (π j) i : ℝ) := by
  unfold labelFlow
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have h := afd3_label_count (R := ℝ) G i (π j)
  unfold labelFlow at h
  rw [h]

theorem afd4_key {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    (G : LabelledGraph m V A) (hG : IsArcFlowGraph G) (hP : RemovalClosed (pathPatterns G))
    (b : Fin m → ℕ) (J : Finset (Fin m)) (f : A → ℝ) (z : ℝ)
    (hc : FlowConservation G f z) (hb : ∀ i, (b i : ℝ) ≤ labelFlow G f i) (hf : ∀ a, 0 ≤ f a) :
    ∃ f' : A → ℝ, ∃ z' : ℝ, ArcFlowFeasible ℝ G b J f' z' ∧ z' ≤ z := by
  obtain ⟨n, π, w, hπ, hw, hsum, hz⟩ := (flow_decomposition G hG).1 f z hf hc
  obtain ⟨x, hx⟩ : ∃ x : (Fin m → ℕ) →₀ ℝ,
      x = ∑ j, Finsupp.single (pattern G (π j)) (w j) := ⟨_, rfl⟩
  have hfeq : f = fun a => ∑ j, w j * ((π j).count a : ℝ) := funext hsum
  have hlab : ∀ i, coverage x i = labelFlow G f i := by
    intro i
    rw [hx, afd4_coverage_sum, hfeq]
    exact (afd4_label_sum G Finset.univ π w i).symm
  have hsupp : ↑x.support ⊆ pathPatterns G := by
    intro p hp
    rw [hx] at hp
    have h1 := Finsupp.support_finsetSum (s := Finset.univ)
      (f := fun j => Finsupp.single (pattern G (π j)) (w j)) (Finset.mem_coe.1 hp)
    rw [Finset.mem_biUnion] at h1
    obtain ⟨j, _, hj⟩ := h1
    have hsing := Finsupp.support_single_subset hj
    rw [Finset.mem_singleton] at hsing
    simp only [pathPatterns, Set.mem_ofPred_eq]
    exact ⟨π j, hπ j, hsing.symm⟩
  have hxnn : ∀ p, 0 ≤ x p := by
    intro p
    rw [hx, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun j _ => by
      rw [Finsupp.single_apply]
      split_ifs <;> simp [hw j]
  have hGG : GGFeasible ℝ (pathPatterns G) b x := by
    unfold GGFeasible
    refine ⟨hsupp, fun i => ?_, hxnn⟩
    rw [hlab i]
    exact hb i
  obtain ⟨x', hx'GG, hx'cov, hx'roll⟩ := (exact_cover_of_cover (pathPatterns G) hP b).2 x hGG
  have hx'' := hx'GG
  unfold GGFeasible at hx''
  obtain ⟨hs', _, hnn'⟩ := hx''
  obtain ⟨f', hf'⟩ := (gg_exact_to_af G b J).2 x' hs' hnn' hx'cov
  refine ⟨f', numRolls x', hf', ?_⟩
  rw [hx, afd4_numRolls_sum] at hx'roll
  rw [hz] at hx'roll
  exact hx'roll

theorem solution {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq V]
    (G : LabelledGraph m V A) (hG : IsArcFlowGraph G) (hP : RemovalClosed (pathPatterns G))
    (b : Fin m → ℕ) (J : Finset (Fin m)) :
    afLP G b J =
      ⨅ (f : A → ℝ) (z : ℝ)
        (_ : FlowConservation G f z ∧ (∀ i, (b i : ℝ) ≤ labelFlow G f i) ∧ (∀ a, 0 ≤ f a)),
        (z : EReal) := by
  classical
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun z => le_iInf fun hc => ?_
    obtain ⟨f', z', hf', hz'⟩ := afd4_key G hG hP b J f z hc.1 hc.2.1 hc.2.2
    unfold afLP
    exact le_trans (iInf_le_of_le f' (iInf_le_of_le z' (iInf_le_of_le hf' le_rfl)))
      (EReal.coe_le_coe_iff.2 hz')
  · unfold afLP
    refine le_iInf fun f => le_iInf fun z => le_iInf fun hfeas => ?_
    obtain ⟨hc, h19, h20, _, hnn⟩ := hfeas
    have hb : ∀ i, (b i : ℝ) ≤ labelFlow G f i := fun i => by
      by_cases hi : i ∈ J
      · exact (h20 i hi).ge
      · exact h19 i hi
    exact iInf_le_of_le f (iInf_le_of_le z (iInf_le_of_le ⟨hc, hb, hnn⟩ le_rfl))
