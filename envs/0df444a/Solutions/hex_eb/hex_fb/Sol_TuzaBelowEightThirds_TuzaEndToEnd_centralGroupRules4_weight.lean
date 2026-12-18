-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.centralGroupRules4_weight
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:39.465718+00:00
-- url     : https://prove2.me/submissions/b64bf8a7-e4f6-4bfe-9331-6f4309096ee8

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
import Definitions.hex_19.hex_76.Def_TuzaBelowEightThirds_Contacts
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2
import Theorems.hex_31.hex_e0.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_gate_partners

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgeLemmas

variable {V : Type*} [DecidableEq V]


end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


 theorem centralRuleFor_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    {q : Finset V} (hq : q ∈ g.sources) {partners : Finset (Finset V)}
    (hpart : ∀ q' ∈ partners, CentralAdj lt g q q') {d : ℕ}
    (hcard : partners.card ≤ d) (hd : d ≤ 3) :
    8 * ruleCount (centralRuleFor lt hg hq partners) ≤
      TuzaContacts.weight d * 2 ^ Fintype.card V := by
  have hspec := greedyGroups_spec lt
  have hqs : q ∈ singleSources lt :=
    hspec.union_eq ▸ mem_groupUnion_iff.mpr ⟨g, hg, hq⟩
  have hc : g.center ∈ singleSides lt q := hspec.center_mem_each g hg q hq
  have hcards := central_noncentral_cards hqs hc
  obtain ⟨a, b, z, x, hab, haz, _, hax, hbx, _, _, _, _, hverts, hapex, _, _, hsides, hce, _⟩ :=
    single_source_group_destruct hqs hc
  obtain ⟨hct, _, _, _, _⟩ := central_noncentral_sets_eq hab hax hbx hverts hapex hsides
  rw [← hce] at hct
  have hw_eq : uniqElem hcards.1 = a := uniqElem_eq hcards.1 hct
  have hu_eq : uniqElem hcards.2.2.2.2.2 = z := uniqElem_eq hcards.2.2.2.2.2 hapex
  let S := partners.biUnion (sourceApexSet lt.O)
  have hS_avoid : ∀ v ∈ S, a ≠ v ∧ z ≠ v := by
    intro v hv
    obtain ⟨q', hq'p, hvq'⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨_, hq'g, hne, J, _, hJ, hcs, hh1, _⟩ := hpart q' hq'p
    obtain ⟨w, u1, u2, hct1, _, hap1, hap2, _, hwu2, hu12, _⟩ :=
      centralAdj_geom hg hq hq'g hne hJ hcs hh1
    have hwa : w = a := Finset.singleton_injective (hct1.symm.trans hct)
    have huz : u1 = z := Finset.singleton_injective (hap1.symm.trans hapex)
    rw [hap2, Finset.mem_singleton] at hvq'
    subst hwa; subst huz; subst hvq'
    exact ⟨hwu2, hu12⟩
  have hS_card : S.card ≤ d := by
    calc
      S.card ≤ ∑ q' ∈ partners, (sourceApexSet lt.O q').card := Finset.card_biUnion_le
      _ = ∑ _q' ∈ partners, 1 := Finset.sum_congr rfl (fun q' hq' => by
          have hq's : q' ∈ singleSources lt :=
            hspec.union_eq ▸ mem_groupUnion_iff.mpr ⟨g, hg, (hpart q' hq').2.1⟩
          have hq'Q : q' ∈ lt.Q := singleSources_subset_Q lt hq's
          exact card_sourceApexSet (lt.Q_pack_G.1 q' hq'Q).card_eq (mem_Q_iff.mp hq'Q).2)
      _ = partners.card := by simp
      _ ≤ d := hcard
  have hle := ruleCount_gate_partners s(uniqElem hcards.1, uniqElem hcards.2.2.2.2.2)
    (fun h => (hS_avoid _ (hw_eq ▸ h)).1 rfl)
    (fun h => (hS_avoid _ (hu_eq ▸ h)).2 rfl)
    (hw_eq ▸ hu_eq ▸ haz)
  exact hle.trans (Nat.mul_le_mul_right _ (gateWeight_le_contacts_weight hS_card hd))


 theorem contacts_covers_imp (cg : TuzaContacts.Graph) (a b c d : Bool)
    (h : TuzaContacts.covers cg a b c d = true) :
    (cg.ab = true → a = true ∨ b = true) ∧
    (cg.ac = true → a = true ∨ c = true) ∧
    (cg.ad = true → a = true ∨ d = true) ∧
    (cg.bc = true → b = true ∨ c = true) ∧
    (cg.bd = true → b = true ∨ d = true) ∧
    (cg.cd = true → c = true ∨ d = true) := by
  simp only [TuzaContacts.covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hab; rcases h.1.1.1.1.1 with (h0 | ha) | hb
    · exact absurd (hab.symm.trans h0) (by decide)
    · exact Or.inl ha
    · exact Or.inr hb
  · intro hac; rcases h.1.1.1.1.2 with (h0 | ha) | hc
    · exact absurd (hac.symm.trans h0) (by decide)
    · exact Or.inl ha
    · exact Or.inr hc
  · intro had; rcases h.1.1.1.2 with (h0 | ha) | hd
    · exact absurd (had.symm.trans h0) (by decide)
    · exact Or.inl ha
    · exact Or.inr hd
  · intro hbc; rcases h.1.1.2 with (h0 | hb) | hc
    · exact absurd (hbc.symm.trans h0) (by decide)
    · exact Or.inl hb
    · exact Or.inr hc
  · intro hbd; rcases h.1.2 with (h0 | hb) | hd
    · exact absurd (hbd.symm.trans h0) (by decide)
    · exact Or.inl hb
    · exact Or.inr hd
  · intro hcd; rcases h.2 with (h0 | hc) | hd
    · exact absurd (hcd.symm.trans h0) (by decide)
    · exact Or.inl hc
    · exact Or.inr hd


 theorem fourCoverBits_spec (cg : TuzaContacts.Graph)
    (htf : TuzaContacts.triangleFree cg = true) :
    let t := fourCoverBits cg htf
    (cg.ab = true → t.1 = true ∨ t.2.1 = true) ∧
    (cg.ac = true → t.1 = true ∨ t.2.2.1 = true) ∧
    (cg.ad = true → t.1 = true ∨ t.2.2.2 = true) ∧
    (cg.bc = true → t.2.1 = true ∨ t.2.2.1 = true) ∧
    (cg.bd = true → t.2.1 = true ∨ t.2.2.2 = true) ∧
    (cg.cd = true → t.2.2.1 = true ∨ t.2.2.2 = true) ∧
    TuzaContacts.cost cg t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ 6 := by
  unfold fourCoverBits
  dsimp only
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (TuzaContacts.four_gate_cover cg htf))))
  have hi := contacts_covers_imp _ _ _ _ _ hsp.1
  exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2, hsp.2.1⟩


 theorem card_centralPartners_pair_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (g : PageGroup V) (q x y : Finset V) :
    (centralPartners lt g q {x, y}).card ≤
      (centralAdjB lt g q x).toNat + (centralAdjB lt g q y).toNat := by
  unfold centralPartners
  by_cases hxy : x = y
  · subst hxy
    have : ({x, x} : Finset (Finset V)) = {x} := by ext z; simp
    rw [this]
    cases hb : centralAdjB lt g q x <;> simp [Finset.filter_singleton, hb]
  · rw [Finset.filter_insert, Finset.filter_singleton]
    cases hx : centralAdjB lt g q x <;> cases hy : centralAdjB lt g q y
    · simp
    · simp
    · simp
    · simp [hxy]

 theorem card_centralPartners_triple_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (g : PageGroup V) (q x y z : Finset V) :
    (centralPartners lt g q {x, y, z}).card ≤
      (centralAdjB lt g q x).toNat + (centralAdjB lt g q y).toNat +
        (centralAdjB lt g q z).toNat := by
  have h1 : (centralPartners lt g q {x, y, z}).card ≤
      (centralAdjB lt g q x).toNat + (centralPartners lt g q {y, z}).card := by
    unfold centralPartners
    rw [Finset.filter_insert]
    cases hx : centralAdjB lt g q x
    · simp
    · simp only [↓reduceIte, Bool.toNat_true]
      exact (Finset.card_insert_le _ _).trans (by omega)
  have h2 := card_centralPartners_pair_le lt g q y z
  omega


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]


end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    (q0 q1 q2 q3 : Finset V)
    (hq0 : q0 ∈ g.sources) (hq1 : q1 ∈ g.sources)
    (hq2 : q2 ∈ g.sources) (hq3 : q3 ∈ g.sources) :
    8 * ((centralGroupRules4 lt hg q0 q1 q2 q3 hq0 hq1 hq2 hq3).map ruleCount).sum ≤
      6 * 2 ^ Fintype.card V := by
  unfold centralGroupRules4
  set cg : TuzaContacts.Graph :=
    ⟨centralAdjB lt g q0 q1, centralAdjB lt g q0 q2, centralAdjB lt g q0 q3,
     centralAdjB lt g q1 q2, centralAdjB lt g q1 q3, centralAdjB lt g q2 q3⟩
  set t := fourCoverBits cg (triangleFree_4 hg q0 q1 q2 q3)
  have hcost := (fourCoverBits_spec cg (triangleFree_4 hg q0 q1 q2 q3)).2.2.2.2.2.2
  have hdeg_le3 : ∀ x y z : Bool, TuzaContacts.deg x y z ≤ 3 := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  have hd0 : (centralPartners lt g q0 {q1, q2, q3}).card ≤ TuzaContacts.deg cg.ab cg.ac cg.ad :=
    card_centralPartners_triple_le lt g q0 q1 q2 q3
  have hd1 : (centralPartners lt g q1 {q0, q2, q3}).card ≤ TuzaContacts.deg cg.ab cg.bc cg.bd := by
    have h := card_centralPartners_triple_le lt g q1 q0 q2 q3
    rw [centralAdjB_symm (q₁ := q1) (q₂ := q0)] at h
    exact h
  have hd2 : (centralPartners lt g q2 {q0, q1, q3}).card ≤ TuzaContacts.deg cg.ac cg.bc cg.cd := by
    have h := card_centralPartners_triple_le lt g q2 q0 q1 q3
    rw [centralAdjB_symm (q₁ := q2) (q₂ := q0), centralAdjB_symm (q₁ := q2) (q₂ := q1)] at h
    exact h
  have hd3 : (centralPartners lt g q3 {q0, q1, q2}).card ≤ TuzaContacts.deg cg.ad cg.bd cg.cd := by
    have h := card_centralPartners_triple_le lt g q3 q0 q1 q2
    rw [centralAdjB_symm (q₁ := q3) (q₂ := q0), centralAdjB_symm (q₁ := q3) (q₂ := q1),
      centralAdjB_symm (q₁ := q3) (q₂ := q2)] at h
    exact h
  have hw0 := bool_cond_rule_weight t.1 _ _
    (centralRuleFor_weight lt hg hq0 (fun _ h => (mem_centralPartners_iff.mp h).2) hd0 (hdeg_le3 _ _ _))
  have hw1 := bool_cond_rule_weight t.2.1 _ _
    (centralRuleFor_weight lt hg hq1 (fun _ h => (mem_centralPartners_iff.mp h).2) hd1 (hdeg_le3 _ _ _))
  have hw2 := bool_cond_rule_weight t.2.2.1 _ _
    (centralRuleFor_weight lt hg hq2 (fun _ h => (mem_centralPartners_iff.mp h).2) hd2 (hdeg_le3 _ _ _))
  have hw3 := bool_cond_rule_weight t.2.2.2 _ _
    (centralRuleFor_weight lt hg hq3 (fun _ h => (mem_centralPartners_iff.mp h).2) hd3 (hdeg_le3 _ _ _))
  simp only [List.map_append, List.sum_append, Nat.mul_add]
  calc
    8 * ((if t.1 = true then [centralRuleFor lt hg hq0 _] else []).map ruleCount).sum +
        8 * ((if t.2.1 = true then [centralRuleFor lt hg hq1 _] else []).map ruleCount).sum +
        8 * ((if t.2.2.1 = true then [centralRuleFor lt hg hq2 _] else []).map ruleCount).sum +
        8 * ((if t.2.2.2 = true then [centralRuleFor lt hg hq3 _] else []).map ruleCount).sum
        ≤ (t.1.toNat * TuzaContacts.weight (TuzaContacts.deg cg.ab cg.ac cg.ad)) * 2 ^ Fintype.card V +
          (t.2.1.toNat * TuzaContacts.weight (TuzaContacts.deg cg.ab cg.bc cg.bd)) * 2 ^ Fintype.card V +
          (t.2.2.1.toNat * TuzaContacts.weight (TuzaContacts.deg cg.ac cg.bc cg.cd)) * 2 ^ Fintype.card V +
          (t.2.2.2.toNat * TuzaContacts.weight (TuzaContacts.deg cg.ad cg.bd cg.cd)) * 2 ^ Fintype.card V :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hw0 hw1) hw2) hw3
    _ = TuzaContacts.cost cg t.1 t.2.1 t.2.2.1 t.2.2.2 * 2 ^ Fintype.card V := by
      unfold TuzaContacts.cost; ring
    _ ≤ 6 * 2 ^ Fintype.card V := Nat.mul_le_mul_right _ hcost
