-- Prove2me | solution 1 for UFThreshold.lemma_S8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:31:22.964863+00:00
-- url     : https://prove2.me/submissions/418aef36-f3ee-46ff-9d44-5d2c30c07730

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open UFThreshold

namespace UFS8

variable {V : Type*} (G : SimpleGraph V) (d b : ℕ → ℝ)

/-- `e'` is linked to `e` at level `k`. -/
def Linked (k : ℕ) (e e' : G.edgeSet) : Prop :=
  e' ∈ edgeBall G e (b k + d k / 2) ∧ e' ∉ edgeBall G e (d k / 2)

lemma mem_succ (N : Set G.edgeSet) (k : ℕ) (e : G.edgeSet) :
    e ∈ nonIsolated G d b N (k + 1) ↔
      e ∈ nonIsolated G d b N k ∧ ∃ e' ∈ nonIsolated G d b N k, Linked G d b k e e' := by
  simp only [nonIsolated, Set.mem_diff, Set.mem_setOf_eq, IsIsolatedIn, IsolatedPair, Linked]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h
    push Not at h
    exact h2 ⟨h1, fun e' he' hl => hl.2 (h e' he' hl.1)⟩
  · rintro ⟨h1, e', he', hl⟩
    refine ⟨h1, fun h => ?_⟩
    exact h.2 e' he' hl

lemma mono (k : ℕ) : ∀ (N N' : Set G.edgeSet), N ⊆ N' →
    nonIsolated G d b N k ⊆ nonIsolated G d b N' k := by
  induction k with
  | zero => intro N N' h; exact h
  | succ k ih =>
    intro N N' h e he
    rw [mem_succ] at he ⊢
    obtain ⟨h1, e', he', hl⟩ := he
    exact ⟨ih N N' h h1, e', ih N N' h he', hl⟩

/-- A finite witness. -/
lemma finite_witness (k : ℕ) : ∀ (N : Set G.edgeSet) (e : G.edgeSet),
    e ∈ nonIsolated G d b N k → ∃ F : Set G.edgeSet, F.Finite ∧ F ⊆ N ∧
      e ∈ nonIsolated G d b F k := by
  induction k with
  | zero =>
    intro N e he
    exact ⟨{e}, Set.finite_singleton e, Set.singleton_subset_iff.mpr he, rfl⟩
  | succ k ih =>
    intro N e he
    rw [mem_succ] at he
    obtain ⟨h1, e', he', hl⟩ := he
    obtain ⟨F1, hF1, hF1N, he1⟩ := ih N e h1
    obtain ⟨F2, hF2, hF2N, he2⟩ := ih N e' he'
    refine ⟨F1 ∪ F2, hF1.union hF2, Set.union_subset hF1N hF2N, ?_⟩
    rw [mem_succ]
    exact ⟨mono G d b k _ _ Set.subset_union_left he1, e',
      mono G d b k _ _ Set.subset_union_right he2, hl⟩

/-- Every configuration implying `e ∈ 𝒩_k` contains a minimal one. -/
lemma exists_minimal (k : ℕ) (N : Set G.edgeSet) (e : G.edgeSet)
    (he : e ∈ nonIsolated G d b N k) :
    ∃ N0 ∈ minimalConfigs G d b k e, N0 ⊆ N := by
  classical
  obtain ⟨F, hF, hFN, heF⟩ := finite_witness G d b k N e he
  -- choose a witness of minimal cardinality among the subsets of `F`
  let P : ℕ → Prop := fun m => ∃ F' : Set G.edgeSet, F' ⊆ F ∧ e ∈ nonIsolated G d b F' k ∧
    F'.ncard = m
  have hP : ∃ m, P m := ⟨F.ncard, F, le_refl _, heF, rfl⟩
  obtain ⟨F', hF'F, heF', hcard⟩ := Nat.find_spec hP
  refine ⟨F', ⟨heF', fun N' hN' heN' => ?_⟩, hF'F.trans hFN⟩
  have hfin : F'.Finite := hF.subset hF'F
  have hlt : N'.ncard < F'.ncard := Set.ncard_lt_ncard hN' hfin
  have := Nat.find_min hP (hcard ▸ hlt)
  exact this ⟨N', (hN'.subset).trans hF'F, heN', rfl⟩

lemma minimal_zero (e : G.edgeSet) (N : Set G.edgeSet) :
    N ∈ minimalConfigs G d b 0 e ↔ N = {e} := by
  constructor
  · rintro ⟨he, hmin⟩
    simp only [nonIsolated] at he hmin
    by_contra hne
    have hsub : ({e} : Set G.edgeSet) ⊂ N := by
      refine ⟨Set.singleton_subset_iff.mpr he, fun h => hne ?_⟩
      exact Set.Subset.antisymm h (Set.singleton_subset_iff.mpr he)
    exact hmin {e} hsub rfl
  · rintro rfl
    refine ⟨rfl, fun N' hN' heN' => ?_⟩
    simp only [nonIsolated] at heN'
    exact hN'.2 (Set.singleton_subset_iff.mpr heN')

/-- Decomposition of a minimal configuration at level `k + 1`. -/
lemma decomp (k : ℕ) (e : G.edgeSet) (N : Set G.edgeSet)
    (hN : N ∈ minimalConfigs G d b (k + 1) e) :
    ∃ e', Linked G d b k e e' ∧ ∃ N1 ∈ minimalConfigs G d b k e,
      ∃ N2 ∈ minimalConfigs G d b k e', N = N1 ∪ N2 := by
  obtain ⟨he, hmin⟩ := hN
  rw [mem_succ] at he
  obtain ⟨h1, e', he', hl⟩ := he
  obtain ⟨N1, hN1, hN1N⟩ := exists_minimal G d b k N e h1
  obtain ⟨N2, hN2, hN2N⟩ := exists_minimal G d b k N e' he'
  refine ⟨e', hl, N1, hN1, N2, hN2, ?_⟩
  have hsub : N1 ∪ N2 ⊆ N := Set.union_subset hN1N hN2N
  by_contra hne
  have hss : N1 ∪ N2 ⊂ N := ⟨hsub, fun h => hne (Set.Subset.antisymm h hsub)⟩
  apply hmin _ hss
  rw [mem_succ]
  exact ⟨mono G d b k _ _ Set.subset_union_left hN1.1, e',
    mono G d b k _ _ Set.subset_union_right hN2.1, hl⟩

/-- Triangle inequality for `EdgeDistLE`. -/
lemma distLE_trans {e e' x : G.edgeSet} {r1 r2 : ℝ} (h1 : EdgeDistLE G e e' r1)
    (h2 : EdgeDistLE G e' x r2) : EdgeDistLE G e x (r1 + r2) := by
  obtain ⟨n1, hn1, hr1⟩ := h1
  obtain ⟨n2, hn2, hr2⟩ := h2
  have htri : edgeDist G e x ≤ edgeDist G e e' + edgeDist G e' x :=
    SimpleGraph.edist_triangle
  rw [hn1, hn2] at htri
  have hfin : edgeDist G e x ≠ ⊤ := by
    intro h
    rw [h] at htri
    exact absurd htri (by simp)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨m, hm.symm, ?_⟩
  rw [← hm] at htri
  have : m ≤ n1 + n2 := by exact_mod_cast htri
  have : (m : ℝ) ≤ n1 + n2 := by exact_mod_cast this
  linarith

lemma distLE_symm {e e' : G.edgeSet} {r : ℝ} (h : EdgeDistLE G e e' r) : EdgeDistLE G e' e r := by
  obtain ⟨n, hn, hr⟩ := h
  refine ⟨n, ?_, hr⟩
  unfold edgeDist at hn ⊢
  rw [SimpleGraph.edist_comm, hn]

lemma distLE_mono {e e' : G.edgeSet} {r r' : ℝ} (h : EdgeDistLE G e e' r) (hr : r ≤ r') :
    EdgeDistLE G e e' r' := by
  obtain ⟨n, hn, hn'⟩ := h
  exact ⟨n, hn, hn'.trans hr⟩

lemma distLE_self (e : G.edgeSet) {r : ℝ} (hr : 0 ≤ r) : EdgeDistLE G e e r :=
  ⟨0, by unfold edgeDist; rw [SimpleGraph.edist_self]; rfl, by simpa using hr⟩

lemma clusterProduct_succ (Λ Δ : ℝ) (k : ℕ) :
    clusterProduct Λ Δ d b (k + 1) =
      Λ * (b k + d k / 2) ^ Δ * (clusterProduct Λ Δ d b k) ^ 2 := by
  unfold clusterProduct
  rw [Finset.prod_range_succ']
  have h1 : ∀ j ∈ Finset.range k,
      (Λ * (b (k + 1 - (j + 1) - 1) + d (k + 1 - (j + 1) - 1) / 2) ^ Δ) ^ (2 ^ (j + 1)) =
        ((Λ * (b (k - j - 1) + d (k - j - 1) / 2) ^ Δ) ^ (2 ^ j)) ^ 2 := by
    intro j _
    rw [show k + 1 - (j + 1) - 1 = k - j - 1 by omega, pow_succ, pow_mul]
  rw [Finset.prod_congr rfl h1, Finset.prod_pow]
  simp only [Nat.sub_zero, Nat.add_sub_cancel, pow_zero, pow_one]
  ring

lemma clusterProduct_nonneg (Λ Δ : ℝ) (hΛ : 0 < Λ) (hdb : ScaleSeq d b) (k : ℕ) :
    0 ≤ clusterProduct Λ Δ d b k := by
  unfold clusterProduct
  refine Finset.prod_nonneg (fun j _ => pow_nonneg (mul_nonneg hΛ.le
    (Real.rpow_nonneg ?_ _)) _)
  have := hdb.2.2 (k - j - 1)
  linarith

end UFS8

open UFS8 in
theorem solution {V : Type*} (G : SimpleGraph V) (d b : ℕ → ℝ) (hdb : ScaleSeq d b) :
    ((∀ k, 3 * d k + 4 * b k ≤ d (k + 1)) →
      (∀ (k : ℕ) (e : G.edgeSet), ∀ N ∈ minimalConfigs G d b k e, N ⊆ edgeBall G e (d k / 4)) ∧
      (∀ (k : ℕ) (e : G.edgeSet), ∀ N ∈ minimalConfigs G d b k e, N.Finite ∧ N.ncard = 2 ^ k)) ∧
    ((∀ k, 4 * d k + 3 * b k ≤ d (k + 1)) →
      ∀ Λ Δ : ℝ, 0 < Λ → 0 < Δ → LocalityBoundReal G Λ Δ →
      ∀ (k : ℕ) (e : G.edgeSet), (minimalConfigs G d b k e).Finite ∧
        ((minimalConfigs G d b k e).ncard : ℝ) ≤ clusterProduct Λ Δ d b k) := by
  classical
  refine ⟨fun hscale => ?_, fun hscale Λ Δ hΛ hΔ hloc => ?_⟩
  · -- part 1, by induction on `k`
    have key : ∀ (k : ℕ) (e : G.edgeSet), ∀ N ∈ minimalConfigs G d b k e,
        N ⊆ edgeBall G e (d k / 4) ∧ N.Finite ∧ N.ncard = 2 ^ k := by
      intro k
      induction k with
      | zero =>
        intro e N hN
        rw [minimal_zero] at hN
        subst hN
        refine ⟨?_, Set.finite_singleton e, by simp⟩
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact distLE_self G x (by have := (hdb.2.2 0).1; linarith)
      | succ k ih =>
        intro e N hN
        obtain ⟨e', hl, N1, hN1, N2, hN2, rfl⟩ := decomp G d b k e N hN
        obtain ⟨hb1, hf1, hc1⟩ := ih e N1 hN1
        obtain ⟨hb2, hf2, hc2⟩ := ih e' N2 hN2
        have hdk := (hdb.2.2 k).1
        have hmono : d k ≤ d (k + 1) := hdb.1 (Nat.le_succ k)
        have hsc := hscale k
        have hdisj : Disjoint N1 N2 := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          apply hl.2
          have h1 := hb1 hx1
          have h2 := distLE_symm G (hb2 hx2)
          have := distLE_trans G h1 h2
          exact distLE_mono G this (by linarith)
        refine ⟨?_, hf1.union hf2, ?_⟩
        · intro x hx
          rcases hx with hx | hx
          · exact distLE_mono G (hb1 hx) (by linarith)
          · have := distLE_trans G hl.1 (hb2 hx)
            exact distLE_mono G this (by linarith)
        · rw [Set.ncard_union_eq hdisj hf1 hf2, hc1, hc2, pow_succ]
          ring
    exact ⟨fun k e N hN => (key k e N hN).1, fun k e N hN => (key k e N hN).2⟩
  · -- part 2, by induction on `k`
    intro k
    induction k with
    | zero =>
      intro e
      have : minimalConfigs G d b 0 e = {{e}} := by
        ext N
        rw [minimal_zero, Set.mem_singleton_iff]
      rw [this]
      refine ⟨Set.finite_singleton _, ?_⟩
      simp [clusterProduct]
    | succ k ih =>
      intro e
      set R := b k + d k / 2 with hR
      have hRpos : 0 < R := by
        have := hdb.2.2 k
        rw [hR]
        linarith
      obtain ⟨hballfin, hballcard⟩ := hloc e R hRpos
      have hfinA := (ih e).1
      set A := hfinA.toFinset with hA
      let S : Finset (Set G.edgeSet) := hballfin.toFinset.biUnion
        (fun e' => Finset.image₂ (· ∪ ·) A (ih e').1.toFinset)
      have hsub : minimalConfigs G d b (k + 1) e ⊆ ↑S := by
        intro N hN
        obtain ⟨e', hl, N1, hN1, N2, hN2, rfl⟩ := decomp G d b k e N hN
        simp only [S, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
          Set.Finite.mem_toFinset]
        refine ⟨e', hl.1, ?_⟩
        rw [Finset.mem_image₂]
        exact ⟨N1, by rw [hA, Set.Finite.mem_toFinset]; exact hN1, N2,
          by rw [Set.Finite.mem_toFinset]; exact hN2, rfl⟩
      refine ⟨(S.finite_toSet).subset hsub, ?_⟩
      have hC := clusterProduct_nonneg d b Λ Δ hΛ hdb k
      calc ((minimalConfigs G d b (k + 1) e).ncard : ℝ)
          ≤ (S.card : ℝ) := by
            have := Set.ncard_le_ncard hsub (S.finite_toSet)
            rw [Set.ncard_coe_finset] at this
            exact_mod_cast this
        _ ≤ ∑ e' ∈ hballfin.toFinset, ((A.card * (ih e').1.toFinset.card : ℕ) : ℝ) := by
            have h1 := Finset.card_biUnion_le (s := hballfin.toFinset)
              (t := fun e' => Finset.image₂ (· ∪ ·) A (ih e').1.toFinset)
            have h2 : ∀ e' ∈ hballfin.toFinset,
                (Finset.image₂ (· ∪ ·) A (ih e').1.toFinset).card ≤
                  A.card * (ih e').1.toFinset.card := fun e' _ => Finset.card_image₂_le _ _ _
            have := h1.trans (Finset.sum_le_sum h2)
            exact_mod_cast this
        _ ≤ ∑ e' ∈ hballfin.toFinset, clusterProduct Λ Δ d b k * clusterProduct Λ Δ d b k := by
            refine Finset.sum_le_sum (fun e' _ => ?_)
            have hAc : (A.card : ℝ) ≤ clusterProduct Λ Δ d b k := by
              rw [hA, ← Set.ncard_eq_toFinset_card _ hfinA]
              exact (ih e).2
            have hBc : ((ih e').1.toFinset.card : ℝ) ≤ clusterProduct Λ Δ d b k := by
              rw [← Set.ncard_eq_toFinset_card _ (ih e').1]
              exact (ih e').2
            push_cast
            exact mul_le_mul hAc hBc (by positivity) hC
        _ = (hballfin.toFinset.card : ℝ) * (clusterProduct Λ Δ d b k) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ Λ * R ^ Δ * (clusterProduct Λ Δ d b k) ^ 2 := by
            have : (hballfin.toFinset.card : ℝ) ≤ Λ * R ^ Δ := by
              rw [← Set.ncard_eq_toFinset_card _ hballfin]
              exact hballcard
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = clusterProduct Λ Δ d b (k + 1) := by
            rw [clusterProduct_succ]
