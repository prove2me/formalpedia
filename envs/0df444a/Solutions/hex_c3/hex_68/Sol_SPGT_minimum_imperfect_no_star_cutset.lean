-- Prove2me | solution 1 for SPGT.minimum_imperfect_no_star_cutset
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:03:25.74385+00:00
-- url     : https://prove2.me/submissions/ca5736e9-4493-4e45-a6a9-d613908ac936

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_c3.hex_6e.Def_PerfectLib_Gasparian
import Theorems.hex_1a.hex_cc.Thm_PerfectGraph_gasparian
import Theorems.hex_33.hex_94.Thm_PerfectGraph_card_le_of_isColOn
import Theorems.hex_e3.hex_52.Thm_PerfectGraph_chromaticNumber_eq_iff_isColOn
import Theorems.hex_ee.hex_e6.Thm_PerfectGraph_card_le_cliqueNum_induce
import Theorems.hex_1c.hex_4f.Thm_PerfectGraph_cliqueNum_induce_mono
import Theorems.hex_5e.hex_b9.Thm_PerfectGraph_exists_clique_card_eq_cliqueNum_induce
import Theorems.hex_55.hex_55.Thm_PerfectGraph_indepNum_induce_eq
import Theorems.hex_de.hex_e7.Thm_StrongPerfectGraph_Main_complement_perfect

open StrongPerfectGraph.Main PerfectGraph SPGT

namespace MI1

variable {V W : Type*}

theorem cliqueNum_le_of_emb [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : G.cliqueNum ≤ H.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hc : H.IsClique ((s.map f.toEmbedding : Finset W) : Set W) := by
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have : a' ≠ b' := fun h => hab (by rw [h])
    exact (f.map_adj_iff).2 (hs.1 ha' hb' this)
  have := hc.card_le_cliqueNum
  simpa [hs.2] using this

theorem chromaticNumber_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.chromaticNumber = H.chromaticNumber :=
  le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)

theorem cliqueNum_eq_of_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.cliqueNum = H.cliqueNum :=
  le_antisymm (cliqueNum_le_of_emb e.toEmbedding) (cliqueNum_le_of_emb e.symm.toEmbedding)

def complEmb {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) : Gᶜ ↪g Hᶜ :=
  ⟨f.toEmbedding, by
    intro a b
    simp only [SimpleGraph.compl_adj, RelEmbedding.coe_toEmbedding]
    rw [f.map_adj_iff, f.injective.ne_iff]⟩

theorem isHole_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {l : List V}
    (h : IsHole G l) : IsHole H (l.map f) := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨by simpa using h4, hnd.map f.injective, ?_⟩
  intro i j
  have hi : i.val < l.length := by simpa using i.2
  have hj : j.val < l.length := by simpa using j.2
  have := hadj ⟨i.val, hi⟩ ⟨j.val, hj⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.length_map] at this ⊢
  rw [f.map_adj_iff]
  exact this

theorem isBerge_of_emb {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (hH : IsBerge H) :
    IsBerge G := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · simpa using hH.1 _ (isHole_map f hc)
  · simpa using hH.2 _ (isHole_map (complEmb f) hc)

/-- Berge graphs with fewer vertices than a minimum imperfect graph are `χ = ω`. -/
theorem chi_eq_of_small [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) [Fintype W] (H : SimpleGraph W) (hW : Fintype.card W < Fintype.card V)
    (hH : IsBerge H) : H.chromaticNumber = (H.cliqueNum : ℕ∞) := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let i1 : H ≃g H.map e.toEmbedding := SimpleGraph.Iso.map e H
  have hB : IsBerge (H.map e.toEmbedding) := isBerge_of_emb i1.symm.toEmbedding hH
  have hP := hG.2.2 _ hW _ hB Set.univ
  let i2 := SimpleGraph.induceUnivIso (H.map e.toEmbedding)
  rw [chromaticNumber_eq_of_iso i2, cliqueNum_eq_of_iso i2] at hP
  rw [chromaticNumber_eq_of_iso i1, cliqueNum_eq_of_iso i1]
  exact hP

theorem minimum_imperfect_chi' [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) :
    (∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞)) ∧
    G.chromaticNumber ≠ (G.cliqueNum : ℕ∞) := by
  classical
  have key : ∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞) := by
    intro X hX
    obtain ⟨v, hv⟩ : ∃ v, v ∉ X := by
      by_contra h; push Not at h; exact hX (Set.eq_univ_iff_forall.2 h)
    have hlt : Fintype.card X < Fintype.card V := Fintype.card_subtype_lt hv
    exact chi_eq_of_small hG (G.induce X) hlt (isBerge_of_emb (SimpleGraph.Embedding.induce X) hG.1)
  refine ⟨key, fun h => hG.2.1 ?_⟩
  intro X
  by_cases hX : X = Set.univ
  · subst hX
    let i := SimpleGraph.induceUnivIso G
    rw [chromaticNumber_eq_of_iso i, cliqueNum_eq_of_iso i]; exact h
  · exact key X hX

end MI1

namespace MI1

theorem walk_shortcut {W : Type*} (B : SimpleGraph W) {u v : W} (w : B.Walk u v)
    (hw : w.length = B.dist u v) (i j : ℕ) (hij : i + 2 ≤ j) (hj : j ≤ w.length) :
    ¬ B.Adj (w.getVert i) (w.getVert j) := by
  intro h
  have := B.dist_le ((w.take i).append (SimpleGraph.Walk.cons h (w.drop j)))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at this
  omega

theorem path_of_reach {V : Type*} (H : SimpleGraph V) (X : Set V) {u v : V} (hu : u ∈ X)
    (hv : v ∈ X) (hr : (H.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ p : List V, IsInducedPath H p ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ z ∈ p, z ∈ X := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hlen : (w.support.map Subtype.val).length = w.length + 1 := by simp
  have hget : ∀ (i : ℕ) (hi : i < (w.support.map Subtype.val).length),
      (w.support.map Subtype.val)[i] = (w.getVert i).val := by
    intro i hi
    rw [List.getElem_map, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
  refine ⟨w.support.map Subtype.val, ⟨List.ne_nil_of_length_pos (by rw [hlen]; omega), ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact List.Nodup.map Subtype.val_injective (w.isPath_of_length_eq_dist hw).support_nodup
  · intro i j
    simp only [List.get_eq_getElem]
    rw [hget i.1 i.2, hget j.1 j.2]
    have hi : i.1 < w.length + 1 := hlen ▸ i.2
    have hj : j.1 < w.length + 1 := hlen ▸ j.2
    constructor
    · intro hadj
      have hadj' : (H.induce X).Adj (w.getVert i.1) (w.getVert j.1) := hadj
      by_contra hne
      push Not at hne
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact walk_shortcut _ w hw i.1 j.1 (by omega) (by omega) hadj'
      · rw [h] at hadj'; exact (H.induce X).irrefl hadj'
      · exact walk_shortcut _ w hw j.1 i.1 (by omega) (by omega) hadj'.symm
    · rintro (h | h)
      · have := w.adj_getVert_succ (i := i.1) (by omega)
        rw [h] at this; exact this
      · have := w.adj_getVert_succ (i := j.1) (by omega)
        rw [h] at this; exact this.symm
  · cases w <;> simp
  · rw [List.getLast?_eq_getElem?, hlen]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega), hget _ (by omega)]
    simp
  · intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨a, _, rfl⟩ := hz
    exact a.2

/-- Along an induced path whose vertices are properly 2-coloured with colours in `{a, b}`,
colours alternate. -/
theorem alternate {V : Type*} (H : SimpleGraph V) (col : V → ℕ) (a b : ℕ)
    (p : List V) (hp : IsInducedPath H p)
    (hab : ∀ z ∈ p, col z = a ∨ col z = b)
    (hcol : ∀ u ∈ p, ∀ v ∈ p, H.Adj u v → col u ≠ col v) :
    ∀ (i : ℕ) (hi : i < p.length), (col p[i] = col (p[0]'(by omega)) ↔ Even i) := by
  intro i
  induction i with
  | zero => intro hi; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have hadj : H.Adj p[i] p[i+1] := by
      have := (hp.2.2 ⟨i, by omega⟩ ⟨i+1, by omega⟩).2 (Or.inl rfl)
      simpa using this
    have hne := hcol _ (List.getElem_mem _) _ (List.getElem_mem _) hadj
    have m0 := hab _ (List.getElem_mem (h := (by omega : 0 < p.length)))
    have mi := hab _ (List.getElem_mem (h := (by omega : i < p.length)))
    have mi1 := hab _ (List.getElem_mem (h := hi))
    rw [Nat.even_add_one, ← h1]
    omega

theorem kempe {V : Type*} (H : SimpleGraph V) (S : Set V) (col : V → ℕ)
    (hcol : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → col u ≠ col v) (a b : ℕ) (hab : a ≠ b)
    (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hcx : col x = a) (hcy : col y = a ∨ col y = b) :
    (∃ p : List V, IsInducedPath H p ∧ p.head? = some x ∧ p.getLast? = some y ∧
        (Even (p.length - 1) ↔ col y = a)) ∨
    (∃ col' : V → ℕ, (∀ u ∈ S, ∀ v ∈ S, H.Adj u v → col' u ≠ col' v) ∧
        (∀ v, col' v = col v ∨ col' v = a ∨ col' v = b) ∧ col' x = b ∧ col' y = col y) := by
  classical
  set X : Set V := {z | z ∈ S ∧ (col z = a ∨ col z = b)} with hXdef
  have hxX : x ∈ X := ⟨hx, Or.inl hcx⟩
  have hyX : y ∈ X := ⟨hy, hcy⟩
  by_cases hr : (H.induce X).Reachable ⟨x, hxX⟩ ⟨y, hyX⟩
  · left
    obtain ⟨p, hp, hh, hl, hmem⟩ := path_of_reach H X hxX hyX hr
    refine ⟨p, hp, hh, hl, ?_⟩
    have hne : p ≠ [] := hp.1
    have hpos : 0 < p.length := List.length_pos_iff.mpr hne
    have h0 : p[0] = x := by
      rw [List.head?_eq_getElem?] at hh
      rw [List.getElem?_eq_getElem hpos] at hh
      exact Option.some.inj hh
    have hL : p[p.length - 1] = y := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
      exact Option.some.inj hl
    have := alternate H col a b p hp (fun z hz => (hmem z hz).2)
      (fun u hu v hv h => hcol u (hmem u hu).1 v (hmem v hv).1 h) (p.length - 1) (by omega)
    rw [hL, h0, hcx] at this
    exact this.symm
  · right
    let comp : V → Prop := fun z => ∃ hz : z ∈ X, (H.induce X).Reachable ⟨x, hxX⟩ ⟨z, hz⟩
    let col' : V → ℕ := fun z => if comp z then (if col z = a then b else a) else col z
    have hcx' : comp x := ⟨hxX, SimpleGraph.Reachable.refl _⟩
    have hcy' : ¬ comp y := fun ⟨_, h⟩ => hr h
    have hext : ∀ u v, comp u → v ∈ S → H.Adj u v → (col v = a ∨ col v = b) → comp v := by
      rintro u v ⟨hu, hru⟩ hv huv hcv
      exact ⟨⟨hv, hcv⟩, hru.trans (SimpleGraph.Adj.reachable (by exact huv))⟩
    refine ⟨col', ?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      have hne := hcol u hu v hv huv
      by_cases cu : comp u <;> by_cases cv : comp v
      · have mu := cu.1.2; have mv := cv.1.2
        simp only [col', cu, cv, if_true]
        split_ifs <;> omega
      · have mu := cu.1.2
        have : ¬ (col v = a ∨ col v = b) := fun h => cv (hext u v cu hv huv h)
        simp only [col', cu, cv, if_true, if_false]
        split_ifs <;> omega
      · have mv := cv.1.2
        have : ¬ (col u = a ∨ col u = b) := fun h => cu (hext v u cv hu huv.symm h)
        simp only [col', cu, cv, if_true, if_false]
        split_ifs <;> omega
      · simp only [col', cu, cv, if_false]; exact hne
    · intro v
      simp only [col']
      split_ifs <;> simp
    · simp only [col', hcx', if_true, hcx]
    · simp only [col', hcy', if_false]

end MI1

namespace MI1

theorem minimp_col {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) :
    (∀ S : Finset V, S ≠ Finset.univ → IsColOn G S (G.induce (S : Set V)).cliqueNum) ∧
    ¬ IsColOn G Finset.univ (G.induce ((Finset.univ : Finset V) : Set V)).cliqueNum := by
  obtain ⟨h1, h2⟩ := minimum_imperfect_chi' G hG
  refine ⟨fun S hS => (chromaticNumber_eq_iff_isColOn G S).1 (h1 _ ?_), fun h => h2 ?_⟩
  · intro h; apply hS; ext z; simp only [Finset.mem_univ, iff_true]
    have : z ∈ (S : Set V) := by rw [h]; trivial
    exact this
  · have := (chromaticNumber_eq_iff_isColOn G Finset.univ).2 h
    rw [show ((Finset.univ : Finset V) : Set V) = Set.univ from Finset.coe_univ] at this
    let i := SimpleGraph.induceUnivIso G
    rw [chromaticNumber_eq_of_iso i, cliqueNum_eq_of_iso i] at this
    exact this

theorem clique_hits {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S K : Finset V)
    (hKS : K ⊆ S) (hK : G.IsClique (K : Set V)) (col : V → ℕ)
    (hcol : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v) (k : ℕ)
    (hlt : ∀ u ∈ S, col u < k) (hk : k ≤ K.card) (c0 : ℕ) (hc0 : c0 < k) :
    ∃ z ∈ K, col z = c0 := by
  by_contra h
  push Not at h
  have hinj : Set.InjOn col (K : Set V) := by
    intro u hu w hw huw
    by_contra hne
    exact hcol u (hKS hu) w (hKS hw) (hK hu hw hne) huw
  have hsub : K.image col ⊆ (Finset.range k).erase c0 := by
    intro t ht
    simp only [Finset.mem_image] at ht
    obtain ⟨z, hz, rfl⟩ := ht
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨h z hz, hlt z (hKS hz)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (by simpa using hc0),
    Finset.card_range] at this
  omega

end MI1

namespace MI1

theorem no_star {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) : ¬ AdmitsStarCutset G := by
  classical
  rintro ⟨C, ⟨v, hvC, hstar⟩, hdis⟩
  obtain ⟨hP, hnot⟩ := minimp_col G hG
  have hdis' : ∃ a, ∃ ha : a ∈ Cᶜ, ∃ b, ∃ hb : b ∈ Cᶜ,
      ¬ (G.induce Cᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    by_contra h; push Not at h; exact hdis h
  obtain ⟨a, ha, b, hb, hab⟩ := hdis'
  let R : Set V := {z | ∃ hz : z ∈ Cᶜ, (G.induce Cᶜ).Reachable ⟨a, ha⟩ ⟨z, hz⟩}
  have haR : a ∈ R := ⟨ha, SimpleGraph.Reachable.refl _⟩
  have hbR : b ∉ R := fun ⟨_, h⟩ => hab h
  have noXY : ∀ z1 z2, z1 ∈ R → z2 ∉ C → z2 ∉ R → ¬ G.Adj z1 z2 := by
    rintro z1 z2 ⟨h1, hr⟩ h2 h2R hadj
    exact h2R ⟨h2, hr.trans (SimpleGraph.Adj.reachable (by exact hadj))⟩
  let S1 : Finset V := Finset.univ.filter (fun z => z ∈ C ∨ z ∈ R)
  let S2 : Finset V := Finset.univ.filter (fun z => z ∈ C ∨ (z ∉ C ∧ z ∉ R))
  have hvS1 : v ∈ S1 := by simp [S1, hvC]
  have hvS2 : v ∈ S2 := by simp [S2, hvC]
  have hS1 : S1 ≠ Finset.univ := by
    intro h
    have : b ∈ S1 := by rw [h]; exact Finset.mem_univ _
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at this
    rcases this with h' | h'
    · exact hb h'
    · exact hbR h'
  have hS2 : S2 ≠ Finset.univ := by
    intro h
    have : a ∈ S2 := by rw [h]; exact Finset.mem_univ _
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at this
    rcases this with h' | h'
    · exact ha h'
    · exact h'.2 haR
  obtain ⟨col1, hlt1, hc1⟩ := hP S1 hS1
  obtain ⟨col2, hlt2, hc2⟩ := hP S2 hS2
  let A : Finset V := Finset.univ.filter
    (fun z => (z ∈ S1 ∧ col1 z = col1 v) ∨ (z ∈ S2 ∧ col2 z = col2 v))
  have hvA : v ∈ A := by simp [A, hvS1]
  -- members of `A` inside `C` are the centre
  have hAC : ∀ z ∈ A, z ∈ C → z = v := by
    intro z hz hzC
    by_contra hne
    have hadj : G.Adj v z := hstar z hzC hne
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨hz1, hcz⟩ | ⟨hz2, hcz⟩
    · exact hc1 v hvS1 z hz1 hadj hcz.symm
    · exact hc2 v hvS2 z hz2 hadj hcz.symm
  have hAind : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w := by
    -- a vertex of A adjacent to v is impossible
    have hv' : ∀ w ∈ A, ¬ G.Adj v w := by
      intro w hw hadj
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨hw1, hcw⟩ | ⟨hw2, hcw⟩
      · exact hc1 v hvS1 w hw1 hadj hcw.symm
      · exact hc2 v hvS2 w hw2 hadj hcw.symm
    intro u hu w hw hadj
    by_cases huv : u = v
    · subst huv; exact hv' w hw hadj
    by_cases hwv : w = v
    · subst hwv; exact hv' u hu hadj.symm
    have huC : u ∉ C := fun h => huv (hAC u hu h)
    have hwC : w ∉ C := fun h => hwv (hAC w hw h)
    simp only [A, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    by_cases huR : u ∈ R <;> by_cases hwR : w ∈ R
    · rcases hu with ⟨_, hcu⟩ | ⟨h, _⟩
      · rcases hw with ⟨_, hcw⟩ | ⟨h, _⟩
        · exact hc1 u (by simp [S1, huR]) w (by simp [S1, hwR]) hadj (hcu.trans hcw.symm)
        · rcases h with h | h
          · exact hwC h
          · exact h.2 hwR
      · rcases h with h | h
        · exact huC h
        · exact h.2 huR
    · exact noXY u w huR hwC hwR hadj
    · exact noXY w u hwR huC huR hadj.symm
    · rcases hu with ⟨h, _⟩ | ⟨_, hcu⟩
      · rcases h with h | h
        · exact huC h
        · exact huR h
      · rcases hw with ⟨h, _⟩ | ⟨_, hcw⟩
        · rcases h with h | h
          · exact hwC h
          · exact hwR h
        · exact hc2 u (by simp [S2, huC, huR]) w (by simp [S2, hwC, hwR]) hadj
            (hcu.trans hcw.symm)
  let T : Finset V := Finset.univ \ A
  have hT : T ≠ Finset.univ := by
    intro h
    have : v ∈ T := by rw [h]; exact Finset.mem_univ _
    simp [T, hvA] at this
  obtain ⟨colT, hltT, hcT⟩ := hP T hT
  set ω := (G.induce ((Finset.univ : Finset V) : Set V)).cliqueNum with hω
  have hω1 : 1 ≤ ω := by
    have := card_le_cliqueNum_induce G (S := Finset.univ) (K := {v}) (by simp) (by simp)
    simpa using this
  have hkT : (G.induce (T : Set V)).cliqueNum + 1 ≤ ω := by
    obtain ⟨K, hKT, hK, hKc⟩ := exists_clique_card_eq_cliqueNum_induce G T
    by_contra hlt
    push Not at hlt
    have hKle : K.card ≤ ω := card_le_cliqueNum_induce G (Finset.subset_univ K) hK
    -- K lies in S1 or in S2
    have hside : K ⊆ S1 ∨ K ⊆ S2 := by
      by_cases h : ∀ z ∈ K, z ∈ C ∨ z ∈ R
      · left; intro z hz; simpa [S1] using h z hz
      · right
        push Not at h
        obtain ⟨z0, hz0, hz0C, hz0R⟩ := h
        intro z hz
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hzC : z ∈ C
        · exact Or.inl hzC
        · right; refine ⟨hzC, fun hzR => ?_⟩
          have hne : z ≠ z0 := fun h => hz0R (h ▸ hzR)
          exact noXY z z0 hzR hz0C hz0R (hK hz hz0 hne)
    have hKA : ∀ z ∈ K, z ∉ A := by
      intro z hz; have := hKT hz; simpa [T] using this
    rcases hside with hK1 | hK2
    · have hle : K.card ≤ (G.induce (S1 : Set V)).cliqueNum :=
        card_le_cliqueNum_induce G hK1 hK
      have hmono : (G.induce (S1 : Set V)).cliqueNum ≤ ω :=
        cliqueNum_induce_mono G (Finset.subset_univ S1)
      obtain ⟨z, hz, hcz⟩ := clique_hits G S1 K hK1 hK col1 hc1 _ hlt1 (by omega) (col1 v)
        (hlt1 v hvS1)
      exact hKA z hz (by simp [A, hK1 hz, hcz])
    · have hle : K.card ≤ (G.induce (S2 : Set V)).cliqueNum :=
        card_le_cliqueNum_induce G hK2 hK
      have hmono : (G.induce (S2 : Set V)).cliqueNum ≤ ω :=
        cliqueNum_induce_mono G (Finset.subset_univ S2)
      obtain ⟨z, hz, hcz⟩ := clique_hits G S2 K hK2 hK col2 hc2 _ hlt2 (by omega) (col2 v)
        (hlt2 v hvS2)
      exact hKA z hz (by simp [A, hK2 hz, hcz])
  apply hnot
  refine ⟨fun z => if z ∈ A then ω - 1 else colT z, ?_, ?_⟩
  · intro z _
    by_cases hz : z ∈ A
    · simp only [hz, if_true]; omega
    · have : z ∈ T := by simp [T, hz]
      have := hltT z this
      simp only [hz, if_false]; omega
  · intro u _ w _ hadj
    by_cases hu : u ∈ A <;> by_cases hw : w ∈ A
    · exact absurd hadj (hAind u hu w hw)
    · have : w ∈ T := by simp [T, hw]
      have := hltT w this
      simp only [hu, hw, if_true, if_false]; omega
    · have : u ∈ T := by simp [T, hu]
      have := hltT u this
      simp only [hu, hw, if_true, if_false]; omega
    · simp only [hu, hw, if_false]
      exact hcT u (by simp [T, hu]) w (by simp [T, hw]) hadj

end MI1

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) : ¬ AdmitsStarCutset G :=
  MI1.no_star G hG

