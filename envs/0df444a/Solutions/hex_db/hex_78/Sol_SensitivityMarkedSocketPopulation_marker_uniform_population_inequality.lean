-- Prove2me | solution 1 for SensitivityMarkedSocketPopulation.marker_uniform_population_inequality
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:10:38.342128+00:00
-- url     : https://prove2.me/submissions/8ebf1fe2-4335-446d-97b4-bb9d2f3fbba1

import Definitions.hex_02.hex_28.Def_Sensitivity214439_PairedSemantic_Solutions_ActiveSocketMacroGeometry
import Definitions.hex_4c.hex_49.Def_Sensitivity214439_PairedSemantic_Solutions_HighHeadGuardBridge
import Definitions.hex_9e.hex_af.Def_Sensitivity214439_PairedSemantic_Solutions_MarkedSocketPopulation
import Definitions.hex_17.hex_9d.Def_Sensitivity214439_PairedSemantic_Solutions_TournamentSocketGuards
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Definitions.hex_6e.hex_12.Def_Sensitivity214439_Phase0_Solutions_TournamentGuardCoverage
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Fin
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace SensitivityActiveSocketGeometry
end SensitivityActiveSocketGeometry
namespace SensitivityActiveSocketPopulation
end SensitivityActiveSocketPopulation
namespace SensitivityGraphPopulation
end SensitivityGraphPopulation
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityMarkedSocketPopulation
end SensitivityMarkedSocketPopulation
namespace SensitivityPseudoforest
end SensitivityPseudoforest
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! Exact marker incidences and clean dominated candidate populations. -/
open SensitivityMarkedSocketPopulation
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open SensitivityActiveSocketGeometry SensitivityActiveSocketPopulation
open SensitivityGraphPopulation SensitivityPseudoforest
set_option autoImplicit false
variable {V S M B I Color : Type} {L : ℕ}


theorem chd {M B : Type} {macroArc : M → M → Prop} {label : M → M → Bool} {internalArc : B → B → Prop}
    (hinternal : CoversPairs internalArc) (active : M × B → Bool)
    {v w : M × B} (h : Conflict macroArc label active v w) :
    DirectedConflict macroArc label internalArc active v w ∨
      DirectedConflict macroArc label internalArc active w v := by
  obtain ⟨hne, h⟩ := h
  by_cases hm : v.1 = w.1
  · have h2 : v.2 ≠ w.2 := fun e => hne (Prod.ext hm e)
    rcases hinternal v.2 w.2 h2 with a | a
    · left
      refine ⟨Or.inr ⟨hm.symm, h2.symm, a⟩, ?_⟩
      unfold pairedCheck
      rw [if_pos hm.symm]
      cases active w <;> simp
    · right
      refine ⟨Or.inr ⟨hm, h2, a⟩, ?_⟩
      unfold pairedCheck
      rw [if_pos hm]
      cases active v <;> simp
  rcases h with h | ⟨a, e⟩ | ⟨a, e⟩
  · exact absurd h hm
  · left
    refine ⟨Or.inl ⟨Ne.symm hm, a⟩, ?_⟩
    unfold pairedCheck
    rw [if_neg (Ne.symm hm), e]; simp
  · right
    refine ⟨Or.inl ⟨hm, a⟩, ?_⟩
    unfold pairedCheck
    rw [if_neg hm, e]; simp

theorem dcle {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop) (active : M × B → Bool)
    (s : Finset (M × B)) (cutoff : ℕ) (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ s, passes row cutoff (socketInput x (v, active v))) (v : M × B) :
    (s.filter (DirectedConflict macroArc label internalArc active v)).card ≤
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x := by
  classical
  unfold guardCount
  have hmem : ∀ w : M × B, ∀ q ∈ pairedCheck label v w, q.1 = w := by
    intro w q hq
    unfold pairedCheck at hq
    split_ifs at hq
    · rcases Finset.mem_insert.1 hq with h | h
      · rw [h]
      · rw [Finset.mem_singleton.1 h]
    · rw [Finset.mem_singleton.1 hq]
  apply Finset.card_le_card_of_injOn (pairedCheck label v)
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨hws, harc, hin⟩ := hw
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, (w, active w), hin, hactive w hws⟩
    unfold pairedTournamentGuards
    rw [Finset.mem_union]
    unfold pairedCheck
    rcases harc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left
      rw [if_neg h1]
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    · right
      rw [if_pos h1]
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, rfl⟩
  · intro a ha b _ heq
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    have h1 := ha.2.2
    rw [heq] at h1
    exact hmem b _ h1

theorem dcirr {M B : Type} (macroArc : M → M → Prop) (label : M → M → Bool) (internalArc : B → B → Prop)
    (active : M × B → Bool) (v : M × B) : ¬ DirectedConflict macroArc label internalArc active v v := by
  rintro ⟨h | h, _⟩
  · exact h.1 rfl
  · exact h.2.1 rfl

theorem lmb {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (active : M × B → Bool) (candidates markers : Finset (M × B))
    (hdisj : Disjoint candidates markers) (cutoff : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ w ∈ candidates, passes row cutoff (socketInput x (w, active w)))
    (hhigh : ∀ w ∈ markers, ∀ b, passes row cutoff (socketInput x (w, b))) (v : M × B) :
    (candidates.filter (DirectedConflict macroArc label internalArc active v)).card +
      (markers.filter (pairedArc macroArc internalArc v)).card ≤
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  unfold guardCount
  have hmem : ∀ w : M × B, ∀ q ∈ pairedCheck label v w, q.1 = w := by
    intro w q hq
    unfold pairedCheck at hq
    split_ifs at hq
    · rcases Finset.mem_insert.1 hq with h | h
      · rw [h]
      · rw [Finset.mem_singleton.1 h]
    · rw [Finset.mem_singleton.1 hq]
  have hne : ∀ w : M × B, ∃ q, q ∈ pairedCheck label v w := by
    intro w
    unfold pairedCheck
    split_ifs
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact ⟨_, Finset.mem_singleton_self _⟩
  have hguard : ∀ w, pairedArc macroArc internalArc v w →
      pairedCheck label v w ∈ pairedTournamentGuards macroArc label internalArc v := by
    intro w harc
    unfold pairedTournamentGuards
    rw [Finset.mem_union]
    unfold pairedCheck
    rcases harc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left
      rw [if_neg h1]
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    · right
      rw [if_pos h1]
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, rfl⟩
  have hprop : ∀ w ∈ candidates.filter (DirectedConflict macroArc label internalArc active v) ∪
      markers.filter (pairedArc macroArc internalArc v),
      pairedArc macroArc internalArc v w ∧ guardActive row cutoff x (pairedCheck label v w) := by
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · rw [Finset.mem_filter] at hw
      exact ⟨hw.2.1, (w, active w), hw.2.2, hactive w hw.1⟩
    · rw [Finset.mem_filter] at hw
      obtain ⟨⟨a, b⟩, hq⟩ := hne w
      have h1 : a = w := hmem w _ hq
      refine ⟨hw.2, (a, b), hq, ?_⟩
      rw [h1]
      exact hhigh w hw.1 b
  apply Finset.card_le_card_of_injOn (pairedCheck label v)
  · intro w hw
    rw [Finset.mem_coe] at hw
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hguard w (hprop w hw).1, (hprop w hw).2⟩
  · intro a _ b _ heq
    obtain ⟨q, hq⟩ := hne a
    have h1 := hmem a q hq
    rw [heq] at hq
    exact h1.symm.trans (hmem b q hq)

open Classical in
theorem degen {V : Type} (R : V → V → Prop) (hirr : ∀ v, ¬ R v v) (q alpha : ℕ) (n : ℕ) :
    ∀ s : Finset V, s.card ≤ n → (∀ v ∈ s, (s.filter (R v)).card ≤ q) →
      ∃ t ⊆ s, (∀ v ∈ t, ∀ w ∈ t, ¬ R v w) ∧ s.card ≤ (2 * q + 1) * t.card := by
  classical
  induction n with
  | zero =>
    intro s hs _
    exact ⟨∅, Finset.empty_subset _, by simp, by omega⟩
  | succ n ih =>
    intro s hs hout
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    have hsum : ∑ b ∈ s, (s.filter (fun a => R a b)).card = ∑ a ∈ s, (s.filter (R a)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have htot : ∑ v ∈ s, ((s.filter (R v)).card + (s.filter (fun a => R a v)).card) ≤ ∑ v ∈ s, 2 * q := by
      rw [Finset.sum_add_distrib, hsum]
      have : ∑ a ∈ s, (s.filter (R a)).card ≤ ∑ a ∈ s, q := Finset.sum_le_sum (fun a ha => hout a ha)
      rw [← Finset.mul_sum, two_mul]
      have h2 : ∑ _a ∈ s, q = q * ∑ _a ∈ s, 1 := by rw [Finset.mul_sum]; simp
      have h3 : q * ∑ _a ∈ s, 1 = ∑ _a ∈ s, q := h2.symm
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at this ⊢
      omega
    obtain ⟨v, hv, hdeg⟩ := Finset.exists_le_of_sum_le hne htot
    set N := insert v (s.filter (R v) ∪ s.filter (fun a => R a v)) with hN
    have hNc : N.card ≤ 2 * q + 1 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      have := Finset.card_union_le (s.filter (R v)) (s.filter (fun a => R a v))
      omega
    have hsub : s \ N ⊆ s := Finset.sdiff_subset
    have hlt : (s \ N).card ≤ n := by
      have : s \ N ⊆ s.erase v := by
        intro a ha
        rw [Finset.mem_sdiff] at ha
        exact Finset.mem_erase.2 ⟨fun e => ha.2 (e ▸ Finset.mem_insert_self _ _), ha.1⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem hv] at this
      omega
    obtain ⟨t, ht, hind, hc⟩ := ih (s \ N) hlt (by
      intro a ha
      refine le_trans (Finset.card_le_card ?_) (hout a (hsub ha))
      intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨hsub hb.1, hb.2⟩)
    have hvt : v ∉ t := fun h => (Finset.mem_sdiff.1 (ht h)).2 (Finset.mem_insert_self _ _)
    have hnadj : ∀ w ∈ t, ¬ R v w ∧ ¬ R w v := by
      intro w hw
      have h := Finset.mem_sdiff.1 (ht hw)
      constructor
      · intro r; exact h.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h.1, r⟩)))
      · intro r; exact h.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h.1, r⟩)))
    refine ⟨insert v t, Finset.insert_subset hv (ht.trans hsub), ?_, ?_⟩
    · intro a ha b hb
      rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
      · rw [ha, hb]; exact hirr v
      · rw [ha]; exact (hnadj b hb).1
      · rw [hb]; exact (hnadj a ha).2
      · exact hind a ha b hb
    · rw [Finset.card_insert_of_notMem hvt, Nat.mul_succ]
      have : s.card ≤ (s \ N).card + N.card := by
        have := Finset.card_le_card_sdiff_add_card (s := s) (t := N)
        omega
      omega

theorem _root_.solution [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hinternal : CoversPairs internalArc) (hcovers : CoversPairs (pairedArc macroArc internalArc))
    (active : M × B → Bool) (candidates markers : Finset (M × B))
    (hdisj : Disjoint candidates markers) (cutoff beta q : ℕ) (hbeta : 0 < beta)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ candidates, passes row cutoff (socketInput x (v, active v)))
    (hbudget : ∀ v ∈ candidates,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x ≤ q)
    (hcap : ∀ marker ∈ markers, ∀ t ⊆ candidates, Independent macroArc label active t →
      (∀ v ∈ t, CleanlyDominates macroArc label active marker.1 v) → t.card ≤ beta) :
    markers.card * candidates.card ≤ markers.card * ((2 * q + 1) * beta) +
      (∑ v ∈ candidates, (toMarkers (pairedArc macroArc internalArc) markers v).card) +
      (∑ marker ∈ markers,
        (failedIntoCandidates row macroArc label internalArc candidates cutoff x marker).card)  := by
  classical
  have hm : ∀ marker ∈ markers, candidates.card ≤ (2 * q + 1) * beta +
      (candidates.filter fun v => pairedArc macroArc internalArc v marker).card +
      (failedIntoCandidates row macroArc label internalArc candidates cutoff x marker).card := by
    intro marker hmk
    have hnot : marker ∉ candidates := fun h => Finset.disjoint_left.1 hdisj h hmk
    set clean := cleanCandidates row macroArc label internalArc candidates cutoff x marker with hcl
    have hsubc : clean ⊆ candidates := Finset.filter_subset _ _
    have hpart : candidates.card ≤ clean.card +
        (candidates.filter fun v => pairedArc macroArc internalArc v marker).card +
        (failedIntoCandidates row macroArc label internalArc candidates cutoff x marker).card := by
      refine le_trans (Finset.card_le_card (t := clean ∪
          (candidates.filter fun v => pairedArc macroArc internalArc v marker) ∪
          failedIntoCandidates row macroArc label internalArc candidates cutoff x marker) ?_)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      intro v hv
      have hne : marker ≠ v := fun e => hnot (e ▸ hv)
      simp only [hcl, Finset.mem_union, cleanCandidates, failedIntoCandidates, Finset.mem_filter]
      rcases hcovers marker v hne with h | h
      · by_cases ha : guardActive row cutoff x (pairedCheck label marker v)
        · exact Or.inr ⟨hv, h, ha⟩
        · exact Or.inl (Or.inl ⟨hv, h, ha⟩)
      · exact Or.inl (Or.inr ⟨hv, h⟩)
    have hdom : ∀ v ∈ clean, CleanlyDominates macroArc label active marker.1 v := by
      intro v hv
      rw [hcl] at hv
      unfold cleanCandidates at hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvc, harc, hna⟩ := hv
      rcases harc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · refine ⟨h2, fun e => hna ⟨(v, active v), ?_, hactive v hvc⟩⟩
        unfold pairedCheck
        rw [if_neg h1, e]; simp
      · refine absurd ⟨(v, active v), ?_, hactive v hvc⟩ hna
        unfold pairedCheck
        rw [if_pos h1]
        cases active v <;> simp
    obtain ⟨t, ht, hind, hc⟩ := degen (DirectedConflict macroArc label internalArc active)
      (dcirr macroArc label internalArc active) q beta clean.card clean le_rfl (by
        intro v hv
        have h1 := dcle row macroArc label internalArc active candidates cutoff x hactive v
        have h2 := le_trans h1 (hbudget v (hsubc hv))
        refine le_trans (Finset.card_le_card ?_) h2
        intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨hsubc hw.1, hw.2⟩)
    have hb : t.card ≤ beta := by
      refine hcap marker hmk t (ht.trans hsubc) (fun a ha b hb h => ?_) (fun v hv => hdom v (ht hv))
      rcases chd hinternal active h with h | h
      · exact hind a ha b hb h
      · exact hind b hb a ha h
    have := le_trans hc (Nat.mul_le_mul_left (2 * q + 1) hb)
    omega
  have hs := Finset.sum_le_sum hm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hs
  have hdc : ∑ marker ∈ markers, (candidates.filter fun v => pairedArc macroArc internalArc v marker).card
      = ∑ v ∈ candidates, (toMarkers (pairedArc macroArc internalArc) markers v).card := by
    simp only [toMarkers, Finset.card_filter]
    exact Finset.sum_comm
  rw [hdc] at hs
  exact hs


