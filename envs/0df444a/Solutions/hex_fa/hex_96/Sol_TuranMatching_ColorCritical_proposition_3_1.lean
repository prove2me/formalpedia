-- Prove2me | solution 1 for TuranMatching.ColorCritical.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:05:49.464914+00:00
-- url     : https://prove2.me/submissions/b3a91d97-ebc0-482c-8d98-43b421426111

import Mathlib
import Definitions.hex_4a.hex_65.Def_TuranMatching_ColorCritical_Setting
import Theorems.hex_31.hex_d9.Thm_TuranMatching_ColorCritical_bigGraph_colorable_matching
import Theorems.hex_bb.hex_4c.Thm_TuranMatching_ColorCritical_card_highDeg_le
import Theorems.hex_d5.hex_de.Thm_TuranMatching_ColorCritical_small_X_bound
import Theorems.hex_31.hex_73.Thm_TuranMatching_ColorCritical_small_X_lt_gNum
import Theorems.hex_e5.hex_bd.Thm_TuranMatching_ColorCritical_low_degree_independent
import Theorems.hex_c4.hex_29.Thm_TuranMatching_ColorCritical_simonovits
import Theorems.hex_53.hex_64.Thm_TuranMatching_ColorCritical_final_count

open Finset SimpleGraph

open TuranMatching.ColorCritical

theorem solution :
    ∃ n₀ : ℕ → ℕ, ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (k : ℕ),
      IsColorCritical H → H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) → 2 < k + 1 →
      ∃ s₀ : ℕ, ∀ s : ℕ, s₀ < s → ∀ n : ℕ, n₀ s < n →
        (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], H.Free G → TuranMatching.Clique.matchingNumber G ≤ s →
            #G.edgeFinset ≤ TuranMatching.Clique.gNum n k s) ∧
        ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), H.Free G ∧ TuranMatching.Clique.matchingNumber G ≤ s ∧
            #G.edgeFinset = TuranMatching.Clique.gNum n k s := by
  refine ⟨fun s => 3 * s ^ 2 + 2 * s, ?_⟩
  intro W _ H k hH hχ hk1
  have hk : 2 ≤ k := by omega
  obtain ⟨N₀, hSim⟩ := simonovits W H k hk hH hχ
  refine ⟨N₀, fun s hs n hn => ?_⟩
  have hs1 : 1 ≤ s := by omega
  have h2s_le_n : 2 * s ≤ n := by nlinarith
  refine ⟨?_, ?_⟩
  · intro G _ hfree hmatch
    let X : Finset (Fin n) := highDeg G s
    have hX_le : #X ≤ s := card_highDeg_le s G hmatch
    rcases lt_or_eq_of_le hX_le with hX_lt | hX_eq
    · have h1 := small_X_bound s G hs1 hmatch hX_lt
      have h2 := small_X_lt_gNum n k s hk hs1 hn
      omega
    · classical
      have hind := low_degree_independent s G hmatch hX_eq
      set m : ℕ := s / (k - 1)
      have hm_le_s : m ≤ s := Nat.div_le_self s (k - 1)
      let Y : Finset (Fin n) := Finset.univ \ X
      have hY_card : #Y = n - s := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin, hX_eq]
      have hm_le_Y : m ≤ #Y := by omega
      obtain ⟨Z, hZY, hZ_card⟩ := Finset.exists_subset_card_eq hm_le_Y
      have hXZ : Disjoint X Z :=
        Finset.disjoint_right.mpr fun z hz => (Finset.mem_sdiff.mp (hZY hz)).2
      let U : Finset (Fin n) := X ∪ Z
      have hU_card : Fintype.card (U : Set (Fin n)) = s + m := by
        change Fintype.card U = s + m
        rw [Fintype.card_coe, Finset.card_union_of_disjoint hXZ, hX_eq, hZ_card]
      let φ : (U : Set (Fin n)) ≃ Fin (s + m) := Fintype.equivFinOfCardEq hU_card
      let G' : SimpleGraph (Fin (s + m)) := (G.induce (U : Set (Fin n))).map φ.toEmbedding
      have hiso : G.induce (U : Set (Fin n)) ≃g G' := Iso.map φ (G.induce (U : Set (Fin n)))
      have hfree' : H.Free G' := fun hcont =>
        hfree ((hcont.trans ⟨hiso.symm.toCopy⟩).trans ⟨Copy.induce G (U : Set (Fin n))⟩)
      have hG'_le : #G'.edgeFinset ≤ TuranMatching.Clique.turanNum (s + m) k :=
        hSim (s + m) (by omega) G' hfree'
      have hcard_eq : #(G.edgeFinset ∩ U.sym2) = #G'.edgeFinset := by
        rw [← hiso.card_edgeFinset_eq]
        let emb : Sym2 (U : Set (Fin n)) ↪ Sym2 (Fin n) :=
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
        have hmap : (G.induce (U : Set (Fin n))).edgeFinset.map emb = G.edgeFinset ∩ U.sym2 := by
          ext e
          induction e using Sym2.ind with | _ u v =>
          simp only [Finset.mem_map, Finset.mem_inter, G.mem_edgeFinset, Finset.mem_sym2_iff, emb,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨e', he', heq⟩
            induction e' using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk] at heq
            have hab : G.Adj a.1 b.1 := (G.induce (U : Set (Fin n))).mem_edgeFinset.mp he'
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨hab, fun x hx => ?_⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact a.2
              · exact b.2
            · refine ⟨hab.symm, fun x hx => ?_⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact b.2
              · exact a.2
          · rintro ⟨huv, hmem⟩
            have huU : u ∈ U := hmem u (Sym2.mem_mk_left u v)
            have hvU : v ∈ U := hmem v (Sym2.mem_mk_right u v)
            exact ⟨s(⟨u, huU⟩, ⟨v, hvU⟩), (G.induce (U : Set (Fin n))).mem_edgeFinset.mpr huv, rfl⟩
        rw [← hmap, Finset.card_map]
      exact final_count hk G X Z hX_eq hXZ hZ_card hind (hcard_eq.trans_le hG'_le)
  · obtain ⟨_, hmatch_eq, hfree_all⟩ := bigGraph_colorable_matching n k s hk h2s_le_n
    exact ⟨TuranMatching.Clique.bigGraph n k s, inferInstance, hfree_all W H hχ,
      le_of_eq hmatch_eq, rfl⟩
