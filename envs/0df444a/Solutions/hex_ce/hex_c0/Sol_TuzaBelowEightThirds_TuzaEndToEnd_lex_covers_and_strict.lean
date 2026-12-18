-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.lex_covers_and_strict
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:45:21.365469+00:00
-- url     : https://prove2.me/submissions/ab77301f-6fa5-488f-9cf5-4c62f23c52a0

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2
import Theorems.hex_a1.hex_00.Thm_TuzaBelowEightThirds_TuzaEndToEnd_eight_mul_tau_le_of_sum_rules
import Theorems.hex_44.hex_ce.Thm_TuzaBelowEightThirds_TuzaEndToEnd_strict_all_zero_slack
import Theorems.hex_c3.hex_2f.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sum_min_two_le_card
import Theorems.hex_60.hex_87.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isFreePage_iff_exists_freeApex
import Theorems.hex_eb.hex_87.Thm_TuzaBelowEightThirds_TuzaEndToEnd_y_eq_lam_add_M24_add_M3
import Theorems.hex_be.hex_81.Thm_TuzaBelowEightThirds_TuzaEndToEnd_card_Q_L_eq_singletonGroups
import Theorems.hex_d7.hex_a6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_crossCoveredGates_fired_by_checkRules
import Theorems.hex_6b.hex_55.Thm_TuzaBelowEightThirds_TuzaEndToEnd_LexTriple_card_links_eq_card_touchedPairedRoots
import Theorems.hex_33.hex_a9.Thm_TuzaBelowEightThirds_TuzaEndToEnd_setAsideRules_for_subset
import Theorems.hex_68.hex_ec.Thm_TuzaBelowEightThirds_TuzaEndToEnd_link_at_most_one_untouched_boundary
import Theorems.hex_5a.hex_8b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_residual_cover
import Theorems.hex_cc.hex_35.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_link_no_set_aside
import Theorems.hex_6f.hex_dd.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_cover
import Theorems.hex_44.hex_fd.Thm_TuzaBelowEightThirds_TuzaEndToEnd_inside_H_covered
import Theorems.hex_f6.hex_bc.Thm_TuzaBelowEightThirds_TuzaEndToEnd_checkRules_weight_nat
import Theorems.hex_6c.hex_32.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_decomposition
import Theorems.hex_58.hex_de.Thm_TuzaBelowEightThirds_TuzaEndToEnd_set_aside_groups_bound

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgeLemmas

variable {V : Type*} [DecidableEq V]


theorem isFreePageA_iff_isFreePage {G : SimpleGraph V} {lt : LexTriple G}
    {q F : Finset V} (hq : q ∈ lt.Q) :
    IsFreePageA G lt.O lt.A lt.P q F ↔ IsFreePage lt q F := by
  have hred : redCount lt.O q = 1 := (mem_Q_iff.mp hq).2
  have hbase_eq : sourceBaseSet lt.O q = {sourceBase lt.O q hred} :=
    sourceBaseSet_eq_singleton hred
  constructor
  · rintro ⟨hFH, e, heq, heRed, heF, hother⟩
    have he_in_base : e ∈ sourceBaseSet lt.O q := Finset.mem_sdiff.mpr ⟨heq, heRed⟩
    rw [hbase_eq, Finset.mem_singleton] at he_in_base
    refine ⟨hq, hFH, ?_, ?_⟩
    · rw [hbase_eq, Finset.singleton_subset_iff, ← he_in_base]
      exact heF
    · intro e' he'
      rw [Finset.mem_sdiff, hbase_eq, Finset.mem_singleton, ← he_in_base] at he'
      exact Finset.mem_sdiff.mpr (hother e' he'.1 he'.2)
  · rintro ⟨_, hFH, hbase_sub, hsides⟩
    refine ⟨hFH, sourceBase lt.O q hred, sourceBase_mem_triEdges hred,
      sourceBase_isRed hred, hbase_sub (by rw [hbase_eq]; simp), ?_⟩
    intro e' he'F he'ne
    have hmem : e' ∈ triEdges F \ sourceBaseSet lt.O q := by
      rw [hbase_eq]
      exact Finset.mem_sdiff.mpr ⟨he'F, by simp [he'ne]⟩
    exact Finset.mem_sdiff.mp (hsides hmem)

theorem zeroFreePageSources_eq_zeroFreeSources [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) :
    zeroFreePageSources G lt.O lt.A lt.P = zeroFreeSources lt := by
  classical
  ext q
  simp only [zeroFreePageSources, zeroFreeSources, Finset.mem_filter, LexTriple.Q]
  constructor
  · rintro ⟨hq, hno⟩
    refine ⟨hq, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hno ?_⟩
    exact ⟨freePageOf lt.O q x, (isFreePageA_iff_isFreePage hq).mpr (mem_freeApices_iff.mp hx)⟩
  · rintro ⟨hq, hemp⟩
    refine ⟨hq, fun ⟨F, hFA⟩ => ?_⟩
    obtain ⟨x, hx, _⟩ := isFreePage_iff_exists_freeApex.mp ((isFreePageA_iff_isFreePage hq).mp hFA)
    rw [hemp] at hx
    exact Finset.notMem_empty x hx

end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


theorem crossCoveredGates_subset_packEdges_O [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    crossCoveredGates lt ⊆ packEdges lt.O := by
  classical
  intro e he
  unfold crossCoveredGates at he
  rw [Finset.mem_biUnion] at he
  obtain ⟨g, hg_f, he_g⟩ := he
  have hg_mem : g ∈ greedyGroups lt := (List.mem_filter.mp (List.mem_toFinset.mp hg_f)).1
  rw [Finset.mem_union] at he_g
  rcases he_g with h1 | h2
  · obtain ⟨q, _, heq⟩ := Finset.mem_biUnion.mp h1
    exact (Finset.mem_inter.mp heq).2
  · obtain ⟨q, hqf, heq⟩ := Finset.mem_biUnion.mp h2
    have hqg : q ∈ g.sources := selectedSet_subset g (Finset.mem_filter.mp hqf).1
    have hqs : q ∈ singleSources lt :=
      (greedyGroups_spec lt).union_eq ▸ mem_groupUnion_iff.mpr ⟨g, hg_mem, hqg⟩
    have hc : g.center ∈ singleSides lt q := (greedyGroups_spec lt).center_mem_each g hg_mem q hqg
    exact (Finset.mem_inter.mp (noncentralGateSet_subset_sourceGates hqs hc heq)).2


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]


/-- Link-exclusion set-aside bound: `u_sa + v ≤ u` for any representative private subset
`R_rep ⊆ Q_L_priv lt` and any subset `S_rem ⊆ setAsideBoundaries`. -/
theorem set_aside_links_bound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (R_rep : Finset (Finset V)) (hRep_sub : R_rep ⊆ Q_L_priv lt)
    (S_rem : Finset (Finset V)) (hS_sa : S_rem ⊆ setAsideBoundaries G lt.O lt.A lt.P) :
    (∑ R' ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P),
      min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2) +
      (R_rep ∩ links lt.O lt.A (Q lt.O lt.P)).card ≤
      (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card := by
  have hsum_le :
      ∑ R' ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P),
        min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2 ≤ S_rem.card :=
    sum_min_two_le_card lt S_rem (fun T hT => (mem_setAsideBoundaries_iff.mp (hS_sa hT)).2.1)
  have hSrem_le : S_rem.card ≤
      (links lt.O lt.A (Q lt.O lt.P) \ (R_rep ∩ links lt.O lt.A (Q lt.O lt.P))).card := by
    refine Finset.card_le_card_of_injOn (boundarySource lt.O lt.P) ?_ ?_
    · intro T hT
      have hTsa := mem_setAsideBoundaries_iff.mp (hS_sa hT)
      refine Finset.mem_sdiff.mpr ⟨hTsa.2.2, ?_⟩
      intro hmem
      have hpriv : IsPrivateSource lt (boundarySource lt.O lt.P T) :=
        (Finset.mem_filter.mp (hRep_sub (Finset.mem_inter.mp hmem).1)).2
      exact private_link_no_set_aside lt hTsa hpriv
    · intro T₁ hT1 T₂ hT2 hbeq
      have h1 := mem_setAsideBoundaries_iff.mp (hS_sa hT1)
      have h2 := mem_setAsideBoundaries_iff.mp (hS_sa hT2)
      exact link_at_most_one_untouched_boundary lt h1.1 h2.1 h1.2.1 h2.2.1 hbeq h1.2.2
  have hsdiff :
      (links lt.O lt.A (Q lt.O lt.P) \ (R_rep ∩ links lt.O lt.A (Q lt.O lt.P))).card +
        (R_rep ∩ links lt.O lt.A (Q lt.O lt.P)).card =
        (links lt.O lt.A (Q lt.O lt.P)).card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  have hlinks_eq :
      (links lt.O lt.A (Q lt.O lt.P)).card = (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card :=
    lt.card_links_eq_card_touchedPairedRoots
  omega

 theorem card_Q_eq_zero_add_single_add_repeated [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) :
    (zeroFreeSources lt).card + (singleSources lt).card + (repeatedSources lt).card = lt.Q.card := by
  have hd01 : Disjoint (zeroFreeSources lt) (singleSources lt) := by
    rw [Finset.disjoint_left]
    intro q h0 h1
    have h0' := (Finset.mem_filter.mp h0).2
    have h1' := (Finset.mem_filter.mp h1).2
    rw [h0', Finset.card_empty] at h1'
    omega
  have hd01_2 : Disjoint (zeroFreeSources lt ∪ singleSources lt) (repeatedSources lt) := by
    rw [Finset.disjoint_left]
    intro q h01 h2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [Finset.mem_union] at h01
    rcases h01 with h0 | h1
    · have h0' := (Finset.mem_filter.mp h0).2
      rw [h0', Finset.card_empty] at h2'
      omega
    · have h1' := (Finset.mem_filter.mp h1).2
      omega
  calc
    (zeroFreeSources lt).card + (singleSources lt).card + (repeatedSources lt).card
        = (zeroFreeSources lt ∪ singleSources lt).card + (repeatedSources lt).card := by
      rw [Finset.card_union_of_disjoint hd01]
    _ = (zeroFreeSources lt ∪ singleSources lt ∪ repeatedSources lt).card := by
      rw [Finset.card_union_of_disjoint hd01_2]
    _ = lt.Q.card := by rw [← Q_eq_source_partition lt]

end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (R_rep : Finset (Finset V))
    (hRep_sub : R_rep ⊆ Q_L_priv lt)
    (hRep_card : R_rep.card = (H_L lt).card)
    (hRep_hinge_inj : ∀ q₁ ∈ R_rep, ∀ q₂ ∈ R_rep, hingeEdgeSet lt q₁ = hingeEdgeSet lt q₂ → q₁ = q₂) :
    ∃ z : (lexCounts lt R_rep).Covers,
      z.s = (singleSources lt).card ∧
      z.h = (repeatedSources lt).card ∧
      z.y = (groupCenters lt).card ∧
      z.L = (Q_L lt).card ∧
      z.M24 = (size24Groups lt).length ∧
      z.M3 = (size3Groups lt).length ∧
      z.b = (Q_L_priv lt).card ∧
      z.lam_safe = (Q_L_safe lt).card ∧
      z.lam_root = (Q_L_root lt).card ∧
      z.v_T_ex = (((Q_L_priv lt ∪ Q_L_safe lt) \ R_rep) ∩ links lt.O lt.A (Q lt.O lt.P)).card ∧
      (1 ≤ lt.O.card → 3 * tau G ≤ 8 * lt.O.card → (lexCounts lt R_rep).Strict z) := by
  classical
  let _ := hRep_hinge_inj
  obtain ⟨mu_nat, CL, _CR, ordRules, _hCLCR, _hCL_sub, hreg, hinit_wt, hzero_wt, hord_wt,
      hinit_false, hout_cov⟩ := boundary_decomposition lt
  let UT := untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)
  let S_rem : Finset (Finset V) :=
    (setAsideBoundaries G lt.O lt.A lt.P).filter
      (fun T => posOfBoundary lt.O lt.A T ∉ CL ∧ Disjoint (triEdges T) (crossCoveredGates lt))
  have hS_sa : S_rem ⊆ setAsideBoundaries G lt.O lt.A lt.P := Finset.filter_subset _ _
  have hS_disj : ∀ T ∈ S_rem, Disjoint (triEdges T) (crossCoveredGates lt) :=
    fun T hT => (Finset.mem_filter.mp hT).2.2
  obtain ⟨saRules, hsa_wt, hsa_cov⟩ := setAsideRules_for_subset lt S_rem (fun T hT => by
    have hTsa := mem_setAsideBoundaries_iff.mp (hS_sa hT)
    exact ⟨hTsa.1, hTsa.2.1⟩)
  let u_sa_nat : ℕ :=
    ∑ R' ∈ UT, min (S_rem.filter (fun T => posOfBoundary lt.O lt.A T = R')).card 2
  let allRules : List (ColorRule V) :=
    initRules G lt.O lt.A (Q lt.O lt.P) ++ zeroFreePageGateRules G lt.O lt.A lt.P ++
      ordRules ++ saRules ++ checkRules lt
  -- Every triangle of `G` is covered under every vertex two-coloring `c` by `allRules`
  have hall_cov : ∀ c : V → Bool, IsTriangleCover G (firedEdges allRules c) := by
    intro c T hT
    by_cases hTH : lt.H.IsNClique 3 T
    · have hhit := inside_H_covered lt hTH c
      intro hdisj
      apply hhit
      apply hdisj.mono_right
      intro e he
      simp only [allRules, firedEdges_append, Finset.mem_union] at he ⊢
      rcases he with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inr h3
    · by_cases hexc : IsSetAsideBoundary G lt.O lt.A lt.P T ∧ posOfBoundary lt.O lt.A T ∉ CL
      · by_cases hinit : Disjoint (triEdges T) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)
        · by_cases hcc : Disjoint (triEdges T) (crossCoveredGates lt)
          · have hT_rem : T ∈ S_rem :=
              Finset.mem_filter.mpr ⟨mem_setAsideBoundaries_iff.mpr hexc.1, hexc.2, hcc⟩
            have hhit := hsa_cov T hT_rem c hinit
            intro hdisj
            apply hhit
            apply hdisj.mono_right
            intro e he
            simp only [allRules, firedEdges_append, Finset.mem_union]
            exact Or.inl (Or.inr he)
          · rw [Finset.not_disjoint_iff] at hcc
            obtain ⟨e, heT, heCC⟩ := hcc
            have heO : e ∈ packEdges lt.O := crossCoveredGates_subset_packEdges_O lt heCC
            have hcr : isCross c e = true := checkTri_blue_crosses lt heT heO hinit
            have heF : e ∈ firedEdges (checkRules lt) c :=
              crossCoveredGates_fired_by_checkRules lt heCC hcr
            intro hdisj
            apply Finset.disjoint_left.mp hdisj heT
            simp only [allRules, firedEdges_append, Finset.mem_union]
            exact Or.inr heF
        · intro hdisj
          apply hinit
          apply hdisj.mono_right
          intro e he
          simp only [allRules, firedEdges_append, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inl he)))
      · have hhit := hout_cov T hT hTH hexc c
        intro hdisj
        apply hhit
        apply hdisj.mono_right
        intro e he
        simp only [allRules, firedEdges_append, Finset.mem_union] at he ⊢
        exact Or.inl (Or.inl he)
  -- Exact non-negative `contacts_nat` with zero `Nat.sub` underflow
  have hchk_wt := checkRules_weight_nat lt
  have hpen_le_bud :
      10 * (size24Groups lt).length + 12 * (size3Groups lt).length + 8 * (Q_L lt).card ≤
        8 * (singleSources lt).card + (Q_L_priv lt).card + 2 * (H_L lt).card := by
    have hmul :
        (10 * (size24Groups lt).length + 12 * (size3Groups lt).length + 8 * (Q_L lt).card) *
          2 ^ Fintype.card V ≤
        (8 * (singleSources lt).card + (Q_L_priv lt).card + 2 * (H_L lt).card) *
          2 ^ Fintype.card V :=
      le_trans (Nat.le_add_left _ _) hchk_wt
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < 2))
  let contacts_nat : ℕ :=
    (8 * (singleSources lt).card + (Q_L_priv lt).card + 2 * (H_L lt).card) -
      (10 * (size24Groups lt).length + 12 * (size3Groups lt).length + 8 * (Q_L lt).card)
  have hcontacts_eq :
      10 * (size24Groups lt).length + 12 * (size3Groups lt).length + 8 * (Q_L lt).card +
        contacts_nat =
        8 * (singleSources lt).card + (Q_L_priv lt).card + 2 * (H_L lt).card := by
    dsimp only [contacts_nat]; omega
  have hchk_le_contacts :
      8 * ((checkRules lt).map ruleCount).sum ≤ contacts_nat * 2 ^ Fintype.card V := by
    have hsplit :
        (8 * (singleSources lt).card + (Q_L_priv lt).card + 2 * (H_L lt).card) * 2 ^ Fintype.card V =
          contacts_nat * 2 ^ Fintype.card V +
          (10 * (size24Groups lt).length + 12 * (size3Groups lt).length + 8 * (Q_L lt).card) *
            2 ^ Fintype.card V := by
      rw [← hcontacts_eq]; ring
    omega
  let boundary_nat : ℕ :=
    4 * mu_nat + 4 * (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card + 2 * u_sa_nat
  let W : ℕ :=
    4 * (3 * lt.O.card + 3 * lt.A.card + lt.Q.card) +
      8 * (zeroFreeSources lt).card + boundary_nat + contacts_nat
  have hW_bound : 8 * (allRules.map ruleCount).sum ≤ W * 2 ^ Fintype.card V := by
    have hzero_eq : (zeroFreePageSources G lt.O lt.A lt.P).card = (zeroFreeSources lt).card := by
      rw [zeroFreePageSources_eq_zeroFreeSources lt]
    rw [hzero_eq] at hzero_wt
    simp only [allRules, List.map_append, List.sum_append, Nat.mul_add]
    have hW_exp : W * 2 ^ Fintype.card V =
        4 * (3 * lt.O.card + 3 * lt.A.card + (Q lt.O lt.P).card) * 2 ^ Fintype.card V +
        8 * (zeroFreeSources lt).card * 2 ^ Fintype.card V +
        (4 * mu_nat + 4 * (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card) * 2 ^ Fintype.card V +
        (2 * u_sa_nat) * 2 ^ Fintype.card V +
        contacts_nat * 2 ^ Fintype.card V := by
      dsimp only [W, boundary_nat]; ring
    rw [hW_exp, hinit_wt, hzero_wt, hord_wt]
    have hsa_wt' : 8 * (saRules.map ruleCount).sum ≤ 2 * u_sa_nat * 2 ^ Fintype.card V := hsa_wt
    omega
  have hcol_nat : 8 * tau G ≤ W := eight_mul_tau_le_of_sum_rules G allRules W hall_cov hW_bound
  have hQ_part := card_Q_eq_zero_add_single_add_repeated lt
  have hQ_part_Z : ((zeroFreeSources lt).card : ℤ) =
      (lt.Q.card : ℤ) - (singleSources lt).card - (repeatedSources lt).card := by
    have hZ : ((zeroFreeSources lt).card + (singleSources lt).card + (repeatedSources lt).card : ℤ) =
        (lt.Q.card : ℤ) := by exact_mod_cast hQ_part
    linarith
  -- Extra toggled bound
  have hvT_bound :
      (((Q_L_priv lt ∪ Q_L_safe lt) \ R_rep) ∩ links lt.O lt.A (Q lt.O lt.P)).card + (H_L lt).card ≤
        (Q_L_priv lt).card + (Q_L_safe lt).card := by
    have hle1 : (((Q_L_priv lt ∪ Q_L_safe lt) \ R_rep) ∩ links lt.O lt.A (Q lt.O lt.P)).card ≤
        ((Q_L_priv lt ∪ Q_L_safe lt) \ R_rep).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hsub_u : R_rep ⊆ Q_L_priv lt ∪ Q_L_safe lt :=
      hRep_sub.trans Finset.subset_union_left
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub_u
    rw [Finset.card_union_of_disjoint (disjoint_Q_L_priv_safe lt), hRep_card] at hsdiff
    omega
  -- Construct the `Tuza.Counts.Covers` witness
  let z : (lexCounts lt R_rep).Covers := {
    s := (singleSources lt).card
    h := (repeatedSources lt).card
    y := (groupCenters lt).card
    L := (Q_L lt).card
    b := (Q_L_priv lt).card
    mu := mu_nat
    M24 := (size24Groups lt).length
    M3 := (size3Groups lt).length
    lam_safe := (Q_L_safe lt).card
    lam_root := (Q_L_root lt).card
    u_sa := u_sa_nat
    v_T_ex := (((Q_L_priv lt ∪ Q_L_safe lt) \ R_rep) ∩ links lt.O lt.A (Q lt.O lt.P)).card
    boundary := boundary_nat
    contacts := contacts_nat
    deficit := by
      unfold Tuza.Counts.eta lexCounts
      dsimp only
      have hAP : (lt.A.card + lt.P.card : ℤ) ≤ lt.O.card := by
        exact_mod_cast lt.A_add_P_card_le_O_card
      linarith
    private_links := Int.natCast_nonneg _
    matching := Int.natCast_nonneg _
    groups24 := Int.natCast_nonneg _
    groups3 := Int.natCast_nonneg _
    root_pages := Int.natCast_nonneg _
    hinges := Int.ofNat_le.mpr (card_H_L_le_card_Q_L_priv lt)
    y_eq := by
      have hy : (groupCenters lt).card =
          (Q_L lt).card + (size24Groups lt).length + (size3Groups lt).length := by
        rw [card_groupCenters lt, y_eq_lam_add_M24_add_M3 lt, card_Q_L_eq_singletonGroups lt]
      exact_mod_cast hy
    L_eq := by exact_mod_cast Q_L_card_eq_partition lt
    set_aside_links := by
      have h := set_aside_links_bound lt R_rep hRep_sub S_rem hS_sa
      have hZ : (u_sa_nat + (R_rep ∩ links lt.O lt.A (Q lt.O lt.P)).card : ℤ) ≤
          (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card := by exact_mod_cast h
      dsimp only [lexCounts]
      linarith
    set_aside_groups := by
      have h := set_aside_groups_bound lt S_rem hS_sa hS_disj
      exact_mod_cast h
    extra_toggled := by
      have hZ : ((((Q_L_priv lt ∪ Q_L_safe lt) \ R_rep) ∩ links lt.O lt.A (Q lt.O lt.P)).card +
          (H_L lt).card : ℤ) ≤ (Q_L_priv lt).card + (Q_L_safe lt).card := by
        exact_mod_cast hvT_bound
      dsimp only [lexCounts]
      linarith
    residual := by
      have h := residual_cover lt
      dsimp only [lexCounts]
      exact_mod_cast h
    pages := by
      have h := page_cover lt
      dsimp only [lexCounts]
      exact_mod_cast h
    regional := by
      dsimp only [lexCounts]
      exact_mod_cast hreg
    boundary_cost := by
      dsimp only [lexCounts, boundary_nat]
      push_cast
      linarith
    contact_cost := by
      dsimp only [lexCounts]
      have hZ : (10 * (size24Groups lt).length + 12 * (size3Groups lt).length + 8 * (Q_L lt).card +
          contacts_nat : ℤ) =
          8 * (singleSources lt).card + (Q_L_priv lt).card + 2 * (H_L lt).card := by
        exact_mod_cast hcontacts_eq
      linarith
    coloring := by
      dsimp only [lexCounts]
      have hZ : (8 * tau G : ℤ) ≤ (W : ℤ) := by exact_mod_cast hcol_nat
      have hWZ : (W : ℤ) =
          4 * (3 * (lt.O.card : ℤ) + 3 * lt.A.card + lt.Q.card) +
          8 * (zeroFreeSources lt).card + boundary_nat + contacts_nat := by
        dsimp only [W]; push_cast; ring
      linarith
  }
  refine ⟨z, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro hk h38
  have htau_lt : tau G < 3 * lt.O.card := by omega
  have hinit_sub_all :
      firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) (fun _ => false) ⊆
        firedEdges allRules (fun _ => false) := by
    intro e he
    simp only [allRules, firedEdges_append, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl he)))
  have hstrict0 : tau G < (firedEdges allRules (fun _ => false)).card :=
    lt_of_lt_of_le htau_lt (hinit_false.trans (Finset.card_le_card hinit_sub_all))
  have hstrict_nat : 8 * tau G + 1 ≤ W :=
    strict_all_zero_slack G allRules W hall_cov hstrict0 hW_bound
  unfold Tuza.Counts.Strict
  dsimp only [z, lexCounts]
  have hZ : (8 * tau G + 1 : ℤ) ≤ (W : ℤ) := by exact_mod_cast hstrict_nat
  have hWZ : (W : ℤ) =
      4 * (3 * (lt.O.card : ℤ) + 3 * lt.A.card + lt.Q.card) +
      8 * (zeroFreeSources lt).card + boundary_nat + contacts_nat := by
    dsimp only [W]; push_cast; ring
  linarith
