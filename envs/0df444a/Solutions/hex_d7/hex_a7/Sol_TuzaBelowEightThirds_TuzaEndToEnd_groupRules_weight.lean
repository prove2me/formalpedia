-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.groupRules_weight
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:43:32.324986+00:00
-- url     : https://prove2.me/submissions/657a02b2-8100-4c19-8711-ca52457455ce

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
import Theorems.hex_95.hex_a1.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_cross_edge
import Theorems.hex_76.hex_07.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_two_gate_exclusive
import Theorems.hex_31.hex_e0.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_gate_partners
import Theorems.hex_f6.hex_bd.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ncOrPrivRuleFor_weight
import Theorems.hex_eb.hex_fb.Thm_TuzaBelowEightThirds_TuzaEndToEnd_centralGroupRules4_weight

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


theorem centralAdj_not_private [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {g : PageGroup V} {q₁ q₂ : Finset V}
    (h : CentralAdj lt g q₁ q₂) :
    ¬ IsPrivateSource lt q₁ ∧ ¬ IsPrivateSource lt q₂ := by
  obtain ⟨_, _, hne, J, _, hJ, hcs, _, _⟩ := h
  have hcard2 : (checkSources lt J).card = 2 := by rw [hcs, Finset.card_pair hne]
  constructor
  · rintro ⟨_, J1, hJ1, hcs1⟩
    exact private_two_gate_exclusive hJ1 hcs1 hJ (by rw [hcs]; simp) hcard2
  · rintro ⟨_, J2, hJ2, hcs2⟩
    exact private_two_gate_exclusive hJ2 hcs2 hJ (by rw [hcs]; simp) hcard2


 theorem bothGatesCrossRules_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q : Finset V} (hq : q ∈ lt.Q) :
    8 * ((bothGatesCrossRules lt q).map ruleCount).sum = 8 * 2 ^ Fintype.card V := by
  have hcard : (sourceGates lt.O q).card = 2 :=
    card_sourceGates (lt.Q_pack_G.1 q hq).card_eq (mem_Q_iff.mp hq).2
  have hsum4 : ∀ L : List (ColorRule V),
      (∀ r ∈ L, 8 * ruleCount r = 4 * 2 ^ Fintype.card V) →
      8 * (L.map ruleCount).sum = 4 * L.length * 2 ^ Fintype.card V := by
    intro L hL
    induction L with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
      rw [hL r (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem r hx))]
      ring
  rw [bothGatesCrossRules, hsum4]
  · rw [List.length_map, Finset.length_toList, hcard]
  · intro r hr
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact ruleCount_cross_edge (not_isDiag_of_mem_triEdges
      (sourceGates_subset_triEdges lt.O q (Finset.mem_toList.mp hg)))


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


 theorem threeCoverBits_spec (ab ac bc : Bool)
    (htf : TuzaContacts.triangleFree ⟨ab, ac, false, bc, false, false⟩ = true) :
    let t := threeCoverBits ab ac bc htf
    (ab = true → t.1 = true ∨ t.2.1 = true) ∧
    (ac = true → t.1 = true ∨ t.2.2 = true) ∧
    (bc = true → t.2.1 = true ∨ t.2.2 = true) ∧
    TuzaContacts.cost ⟨ab, ac, false, bc, false, false⟩ t.1 t.2.1 t.2.2 false ≤ 3 := by
  unfold threeCoverBits
  dsimp only
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (TuzaContacts.three_gate_cover ab ac bc htf)))
  have hi := contacts_covers_imp _ _ _ _ _ hsp.1
  exact ⟨hi.1, hi.2.1, hi.2.2.2.1, hsp.2.1⟩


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


 theorem centralGroupRules3_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    (q0 q1 q2 : Finset V) (hq0 : q0 ∈ g.sources) (hq1 : q1 ∈ g.sources) (hq2 : q2 ∈ g.sources) :
    8 * ((centralGroupRules3 lt hg q0 q1 q2 hq0 hq1 hq2).map ruleCount).sum ≤
      3 * 2 ^ Fintype.card V := by
  unfold centralGroupRules3
  set ab := centralAdjB lt g q0 q1
  set ac := centralAdjB lt g q0 q2
  set bc := centralAdjB lt g q1 q2
  set t := threeCoverBits ab ac bc (triangleFree_3 hg q0 q1 q2)
  have hcost := (threeCoverBits_spec ab ac bc (triangleFree_3 hg q0 q1 q2)).2.2.2
  have hdeg_le3 : ∀ x y : Bool, TuzaContacts.deg x y false ≤ 3 := by
    intro x y; cases x <;> cases y <;> decide
  have hd0 : (centralPartners lt g q0 {q1, q2}).card ≤ TuzaContacts.deg ab ac false := by
    simpa [TuzaContacts.deg, ab, ac] using card_centralPartners_pair_le lt g q0 q1 q2
  have hd1 : (centralPartners lt g q1 {q0, q2}).card ≤ TuzaContacts.deg ab bc false := by
    have h := card_centralPartners_pair_le lt g q1 q0 q2
    rw [centralAdjB_symm (q₁ := q1) (q₂ := q0)] at h
    simpa [TuzaContacts.deg, ab, bc] using h
  have hd2 : (centralPartners lt g q2 {q0, q1}).card ≤ TuzaContacts.deg ac bc false := by
    have h := card_centralPartners_pair_le lt g q2 q0 q1
    rw [centralAdjB_symm (q₁ := q2) (q₂ := q0), centralAdjB_symm (q₁ := q2) (q₂ := q1)] at h
    simpa [TuzaContacts.deg, ac, bc] using h
  have hw0 := bool_cond_rule_weight t.1 _ _
    (centralRuleFor_weight lt hg hq0 (fun _ h => (mem_centralPartners_iff.mp h).2) hd0 (hdeg_le3 ab ac))
  have hw1 := bool_cond_rule_weight t.2.1 _ _
    (centralRuleFor_weight lt hg hq1 (fun _ h => (mem_centralPartners_iff.mp h).2) hd1 (hdeg_le3 ab bc))
  have hw2 := bool_cond_rule_weight t.2.2 _ _
    (centralRuleFor_weight lt hg hq2 (fun _ h => (mem_centralPartners_iff.mp h).2) hd2 (hdeg_le3 ac bc))
  simp only [List.map_append, List.sum_append, Nat.mul_add]
  have hsum_le :
      t.1.toNat * TuzaContacts.weight (TuzaContacts.deg ab ac false) +
      t.2.1.toNat * TuzaContacts.weight (TuzaContacts.deg ab bc false) +
      t.2.2.toNat * TuzaContacts.weight (TuzaContacts.deg ac bc false) ≤ 3 := by
    simpa [TuzaContacts.cost] using hcost
  calc
    8 * ((if t.1 = true then [centralRuleFor lt hg hq0 _] else []).map ruleCount).sum +
        8 * ((if t.2.1 = true then [centralRuleFor lt hg hq1 _] else []).map ruleCount).sum +
        8 * ((if t.2.2 = true then [centralRuleFor lt hg hq2 _] else []).map ruleCount).sum
        ≤ (t.1.toNat * TuzaContacts.weight (TuzaContacts.deg ab ac false)) * 2 ^ Fintype.card V +
          (t.2.1.toNat * TuzaContacts.weight (TuzaContacts.deg ab bc false)) * 2 ^ Fintype.card V +
          (t.2.2.toNat * TuzaContacts.weight (TuzaContacts.deg ac bc false)) * 2 ^ Fintype.card V :=
      Nat.add_le_add (Nat.add_le_add hw0 hw1) hw2
    _ = (t.1.toNat * TuzaContacts.weight (TuzaContacts.deg ab ac false) +
         t.2.1.toNat * TuzaContacts.weight (TuzaContacts.deg ab bc false) +
         t.2.2.toNat * TuzaContacts.weight (TuzaContacts.deg ac bc false)) * 2 ^ Fintype.card V := by
      ring
    _ ≤ 3 * 2 ^ Fintype.card V := Nat.mul_le_mul_right _ hsum_le


 theorem centralGroupRules_weight_3 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    (h3 : g.sources.card = 3) :
    8 * ((centralGroupRules lt hg).map ruleCount).sum ≤ 3 * 2 ^ Fintype.card V := by
  have hsl : (selectedList g).length = 3 := by rw [selectedList_length, h3]; rfl
  have hnot2 : ¬ ((selectedList g).length = 2) := by omega
  unfold centralGroupRules
  rw [dif_neg hnot2, dif_pos hsl]
  exact centralGroupRules3_weight lt hg _ _ _ _ _ _

 theorem centralGroupRules_weight_4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    (h4 : 4 ≤ g.sources.card) :
    8 * ((centralGroupRules lt hg).map ruleCount).sum ≤ 6 * 2 ^ Fintype.card V := by
  have hsl : (selectedList g).length = 4 := by rw [selectedList_length, min_eq_right h4]
  have hnot2 : ¬ ((selectedList g).length = 2) := by omega
  have hnot3 : ¬ ((selectedList g).length = 3) := by omega
  unfold centralGroupRules
  rw [dif_neg hnot2, dif_neg hnot3,
    dif_pos hsl]
  exact centralGroupRules4_weight lt hg _ _ _ _ _ _ _ _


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
    (lt : LexTriple G) (idx : Fin (greedyGroups lt).length) :
    let g := (greedyGroups lt)[idx.1]
    8 * ((groupRules lt idx).map ruleCount).sum +
      (if g.sources.card = 1 then 0 else if g.sources.card = 3 then 12 else 10) *
        2 ^ Fintype.card V ≤
      (if g.sources.card = 1 then 0 else 8 * g.sources.card) * 2 ^ Fintype.card V := by
  classical
  set g := (greedyGroups lt)[idx.1]
  have hg_mem : g ∈ greedyGroups lt := List.getElem_mem idx.2
  have hpos : 1 ≤ g.sources.card := Finset.card_pos.mpr ((greedyGroups_spec lt).nonempty_each g hg_mem)
  by_cases h1 : g.sources.card = 1
  · unfold groupRules
    simp [g, h1]
  · simp only [h1, ↓reduceIte]
    unfold groupRules
    have h1' : ¬ ((greedyGroups lt)[idx.1].sources.card = 1) := h1
    simp only [h1', ↓reduceIte, List.map_append, List.sum_append, Nat.mul_add]
    change (8 * ((((unselectedSet g).toList.map (bothGatesCrossRules lt)).flatten).map ruleCount).sum +
        8 * (((selectedSet g).attach.toList.map (ncOrPrivRuleFor lt idx)).map ruleCount).sum +
        8 * ((centralGroupRules lt hg_mem).map ruleCount).sum) +
        (if g.sources.card = 3 then 12 else 10) * 2 ^ Fintype.card V ≤
        (8 * g.sources.card) * 2 ^ Fintype.card V
    -- Unselected rules weight: 8 * (unselectedSet g).card * 2^|V|
    have hunsel_wt :
        8 * ((((unselectedSet g).toList.map (bothGatesCrossRules lt)).flatten).map ruleCount).sum =
          (8 * (unselectedSet g).card) * 2 ^ Fintype.card V := by
      have hflat : ∀ L : List (Finset V),
          (∀ q ∈ L, q ∈ lt.Q) →
          8 * (((L.map (bothGatesCrossRules lt)).flatten).map ruleCount).sum =
            (8 * L.length) * 2 ^ Fintype.card V := by
        intro L hL
        induction L with
        | nil => simp
        | cons q qs ih =>
          simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
            List.length_cons, Nat.mul_add]
          rw [bothGatesCrossRules_weight lt (hL q (List.mem_cons_self ..)),
            ih (fun x hx => hL x (List.mem_cons_of_mem q hx))]
          ring
      rw [hflat, Finset.length_toList]
      intro q hq
      have hqg : q ∈ g.sources := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hq)).1
      exact singleSources_subset_Q lt ((greedyGroups_spec lt).union_eq ▸
        mem_groupUnion_iff.mpr ⟨g, hg_mem, hqg⟩)
    -- Helper: sum of ruleCounts over a list bounded by c * L.length
    have hlist_le : ∀ (L : List { q : Finset V // q ∈ selectedSet g }) (c0 : ℕ),
        (∀ q ∈ L, 8 * ruleCount (ncOrPrivRuleFor lt idx q) ≤ c0 * 2 ^ Fintype.card V) →
        8 * ((L.map (ncOrPrivRuleFor lt idx)).map ruleCount).sum ≤
          (c0 * L.length) * 2 ^ Fintype.card V := by
      intro L c0 hL
      induction L with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
        have h1'' := hL q (List.mem_cons_self ..)
        have h2'' := ih (fun x hx => hL x (List.mem_cons_of_mem q hx))
        calc
          8 * ruleCount (ncOrPrivRuleFor lt idx q) +
              8 * ((qs.map (ncOrPrivRuleFor lt idx)).map ruleCount).sum
              ≤ c0 * 2 ^ Fintype.card V + c0 * qs.length * 2 ^ Fintype.card V :=
            Nat.add_le_add h1'' h2''
          _ = (c0 * qs.length + c0 * 1) * 2 ^ Fintype.card V := by ring
    have hcases : g.sources.card = 2 ∨ g.sources.card = 3 ∨ 4 ≤ g.sources.card := by omega
    rcases hcases with h2 | h3 | h4
    · -- Case δ = 2
      have hnot3 : ¬ (g.sources.card = 3) := by omega
      simp only [hnot3, ↓reduceIte]
      have hu0 : (unselectedSet g).card = 0 := by rw [card_unselectedSet, h2]; rfl
      have hsel2 : (selectedSet g).card = 2 := by rw [card_selectedSet, h2]; rfl
      have hsl2 : (selectedList g).length = 2 := by rw [selectedList_length, h2]; rfl
      rw [hunsel_wt, hu0, mul_zero, zero_mul, zero_add]
      set q0 := (selectedList g)[0]'(by omega)
      set q1 := (selectedList g)[1]'(by omega)
      have hq0_g : q0 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
      have hq1_g : q1 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
      have hsel_eq : selectedSet g = {q0, q1} := by
        ext q
        rw [selectedSet, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hq
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
          have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> exact List.getElem_mem _
      by_cases hadj : CentralAdj lt g q0 q1
      · have ⟨hnp0, hnp1⟩ := centralAdj_not_private hadj
        have hnc_wt : 8 * (((selectedSet g).attach.toList.map (ncOrPrivRuleFor lt idx)).map ruleCount).sum ≤
            4 * 2 ^ Fintype.card V := by
          have h := hlist_le (selectedSet g).attach.toList 2 (fun q _ => by
            have hnp : ¬ IsPrivateSource lt q.1 := by
              have hqmem : q.1 ∈ ({q0, q1} : Finset (Finset V)) := hsel_eq ▸ q.2
              rw [Finset.mem_insert, Finset.mem_singleton] at hqmem
              rcases hqmem with hq0' | hq1'
              · exact hq0' ▸ hnp0
              · exact hq1' ▸ hnp1
            exact (ncOrPrivRuleFor_weight lt idx q).2.2.1 hnp h2)
          rw [Finset.length_toList, Finset.card_attach, hsel2] at h
          exact h
        have hcent_wt : 8 * ((centralGroupRules lt hg_mem).map ruleCount).sum ≤ 2 * 2 ^ Fintype.card V := by
          unfold centralGroupRules
          rw [dif_pos hsl2]
          unfold centralGroupRules2
          have h01 : centralAdjB lt g ((selectedList g)[0]'(by omega)) ((selectedList g)[1]'(by omega)) = true :=
            centralAdjB_eq_true.mpr hadj
          simp only [h01, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hcw := centralRuleFor_weight lt hg_mem hq0_g
            (fun q' hq' => (Finset.mem_singleton.mp hq') ▸ hadj) (d := 1)
            (by rw [Finset.card_singleton]) (by omega)
          have hw1 : TuzaContacts.weight 1 = 2 := by decide
          rw [hw1] at hcw
          exact hcw
        have htot : 4 * 2 ^ Fintype.card V + 2 * 2 ^ Fintype.card V + 10 * 2 ^ Fintype.card V =
            8 * g.sources.card * 2 ^ Fintype.card V := by rw [h2]; ring
        omega
      · have hnc_wt : 8 * (((selectedSet g).attach.toList.map (ncOrPrivRuleFor lt idx)).map ruleCount).sum ≤
            6 * 2 ^ Fintype.card V := by
          have h := hlist_le (selectedSet g).attach.toList 3 (fun q _ => by
            by_cases hp : IsPrivateSource lt q.1
            · exact le_of_eq ((ncOrPrivRuleFor_weight lt idx q).1 hp)
            · exact ((ncOrPrivRuleFor_weight lt idx q).2.2.1 hp h2).trans
                (Nat.mul_le_mul_right _ (by omega)))
          rw [Finset.length_toList, Finset.card_attach, hsel2] at h
          exact h
        have hcent_wt : 8 * ((centralGroupRules lt hg_mem).map ruleCount).sum = 0 := by
          unfold centralGroupRules
          rw [dif_pos hsl2]
          unfold centralGroupRules2
          have h01 : centralAdjB lt g ((selectedList g)[0]'(by omega)) ((selectedList g)[1]'(by omega)) = false :=
            Bool.eq_false_iff.mpr (fun h => hadj (centralAdjB_eq_true.mp h))
          simp only [h01, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, mul_zero]
        have htot : 6 * 2 ^ Fintype.card V + 0 + 10 * 2 ^ Fintype.card V =
            8 * g.sources.card * 2 ^ Fintype.card V := by rw [h2]; ring
        omega
    · -- Case δ = 3
      simp only [h3, ↓reduceIte]
      have hu0 : (unselectedSet g).card = 0 := by rw [card_unselectedSet, h3]; rfl
      have hsel3 : (selectedSet g).card = 3 := by rw [card_selectedSet, h3]; rfl
      rw [hunsel_wt, hu0, mul_zero, zero_mul, zero_add]
      have hnc_wt : 8 * (((selectedSet g).attach.toList.map (ncOrPrivRuleFor lt idx)).map ruleCount).sum ≤
          9 * 2 ^ Fintype.card V := by
        have h := hlist_le (selectedSet g).attach.toList 3 (fun q _ => by
          by_cases hp : IsPrivateSource lt q.1
          · exact le_of_eq ((ncOrPrivRuleFor_weight lt idx q).1 hp)
          · exact (ncOrPrivRuleFor_weight lt idx q).2.2.2 hp h3)
        rw [Finset.length_toList, Finset.card_attach, hsel3] at h
        exact h
      have hcent_wt := centralGroupRules_weight_3 lt hg_mem h3
      have htot : 9 * 2 ^ Fintype.card V + 3 * 2 ^ Fintype.card V + 12 * 2 ^ Fintype.card V =
          8 * 3 * 2 ^ Fintype.card V := by ring
      omega
    · -- Case δ ≥ 4
      have hnot3 : ¬ (g.sources.card = 3) := by omega
      simp only [hnot3, ↓reduceIte]
      have hu_card : (unselectedSet g).card = g.sources.card - 4 := by
        rw [card_unselectedSet, min_eq_right h4]
      have hsel4 : (selectedSet g).card = 4 := by
        rw [card_selectedSet, min_eq_right h4]
      rw [hunsel_wt, hu_card]
      have hnc_wt : 8 * (((selectedSet g).attach.toList.map (ncOrPrivRuleFor lt idx)).map ruleCount).sum ≤
          16 * 2 ^ Fintype.card V := by
        have h := hlist_le (selectedSet g).attach.toList 4 (fun q _ => by
          by_cases hp : IsPrivateSource lt q.1
          · exact (le_of_eq ((ncOrPrivRuleFor_weight lt idx q).1 hp)).trans
              (Nat.mul_le_mul_right _ (by omega))
          · exact le_of_eq ((ncOrPrivRuleFor_weight lt idx q).2.1 hp h4))
        rw [Finset.length_toList, Finset.card_attach, hsel4] at h
        exact h
      have hcent_wt := centralGroupRules_weight_4 lt hg_mem h4
      have htot : 8 * (g.sources.card - 4) + 16 + 6 + 10 = 8 * g.sources.card := by omega
      have htot' : 8 * (g.sources.card - 4) * 2 ^ Fintype.card V + 16 * 2 ^ Fintype.card V +
          6 * 2 ^ Fintype.card V + 10 * 2 ^ Fintype.card V =
          8 * g.sources.card * 2 ^ Fintype.card V := by
        rw [← htot]; ring
      omega
