-- Prove2me | solution 1 for CombOpt.MatroidPolytope.matchingIndep_isMatroid
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T10:34:11.51919+00:00
-- url     : https://prove2.me/submissions/a5cb62a3-686e-4627-abef-dd10e654235c

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_96.hex_35.Def_CombOpt_MatroidPolytope_Graph_matchingIndep

namespace CombOpt.MatroidPolytope.MatchingAug

variable {V E : Type*} (G : Graph V E)

/-- `M` covers `v`. -/
def Cov (M : Finset E) (v : V) : Prop := ∃ e ∈ M, v ∈ G.ends e

variable {G}

lemma matching_mono {M M' : Finset E} (h : G.IsMatching M) (hs : M' ⊆ M) : G.IsMatching M' :=
  ⟨fun e he => h.1 e (hs he), fun e he f hf hef v hv => h.2 e (hs he) f (hs hf) hef v hv⟩

lemma matching_uniq {M : Finset E} (h : G.IsMatching M) {e f : E} (he : e ∈ M) (hf : f ∈ M)
    {v : V} (hve : v ∈ G.ends e) (hvf : v ∈ G.ends f) : e = f := by
  by_contra hne
  exact h.2 e he f hf hne v hve hvf

lemma matching_insert [DecidableEq E] {M : Finset E} (h : G.IsMatching M) {e : E}
    (hd : ¬ (G.ends e).IsDiag) (hc : ∀ v ∈ G.ends e, ¬ Cov G M v) :
    G.IsMatching (insert e M) := by
  refine ⟨fun g hg => ?_, fun g hg f hf hgf v hv hv' => ?_⟩
  · rcases Finset.mem_insert.1 hg with rfl | hg
    · exact hd
    · exact h.1 g hg
  · rcases Finset.mem_insert.1 hg with hge | hg <;> rcases Finset.mem_insert.1 hf with hfe | hf
    · exact hgf (hge.trans hfe.symm)
    · exact hc v (hge ▸ hv) ⟨f, hf, hv'⟩
    · exact hc v (hfe ▸ hv') ⟨g, hg, hv⟩
    · exact h.2 g hg f hf hgf v hv hv'

lemma aug [DecidableEq V] [DecidableEq E] (n : ℕ) :
    ∀ (M₁ M₂ : Finset E) (J₁ J₂ : Finset V), M₂.card = n → G.IsMatching M₁ →
      G.IsMatching M₂ → (∀ x ∈ J₁, Cov G M₁ x) → (∀ x ∈ J₂, Cov G M₂ x) →
      J₁.card < J₂.card →
      ∃ y ∈ J₂, y ∉ J₁ ∧ ∃ M ⊆ M₁ ∪ M₂, G.IsMatching M ∧ ∀ x ∈ insert y J₁, Cov G M x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M₁ M₂ J₁ J₂ hn hM₁ hM₂ hJ₁ hJ₂ hlt
  by_cases h0 : ∃ y ∈ J₂, y ∉ J₁ ∧ Cov G M₁ y
  · obtain ⟨y, hy, hyJ, hyc⟩ := h0
    refine ⟨y, hy, hyJ, M₁, Finset.subset_union_left, hM₁, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hyc
    · exact hJ₁ x hx
  push Not at h0
  obtain ⟨v, hvJ₂, hvc⟩ : ∃ v ∈ J₂, ¬ Cov G M₁ v := by
    by_contra hc
    push Not at hc
    have : J₂ ⊆ J₁ := fun x hx => by
      by_contra hxJ
      exact h0 x hx hxJ (hc x hx)
    exact absurd (Finset.card_le_card this) (by omega)
  have hvJ₁ : v ∉ J₁ := fun h => hvc (hJ₁ v h)
  obtain ⟨e, heM₂, hve⟩ := hJ₂ v hvJ₂
  obtain ⟨u, heu⟩ := Sym2.mem_iff_exists.1 hve
  have hdiag_e := hM₂.1 e heM₂
  have huv : u ≠ v := by
    intro h; apply hdiag_e; rw [heu, h]; exact Sym2.mk_isDiag_iff.2 rfl
  have hue : u ∈ G.ends e := by rw [heu]; exact Sym2.mem_mk_right v u
  have heM₁ : e ∉ M₁ := fun h => hvc ⟨e, h, hve⟩
  by_cases hu : Cov G M₁ u
  swap
  · refine ⟨v, hvJ₂, hvJ₁, insert e M₁, ?_, matching_insert hM₁ hdiag_e ?_, ?_⟩
    · exact Finset.insert_subset (Finset.mem_union_right _ heM₂) Finset.subset_union_left
    · intro x hx
      rw [heu, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hvc
      · exact hu
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨e, Finset.mem_insert_self _ _, hve⟩
      · obtain ⟨g, hg, hxg⟩ := hJ₁ x hx
        exact ⟨g, Finset.mem_insert_of_mem hg, hxg⟩
  obtain ⟨f, hfM₁, huf⟩ := hu
  obtain ⟨w, hfw⟩ := Sym2.mem_iff_exists.1 huf
  have hdiag_f := hM₁.1 f hfM₁
  have hwu : w ≠ u := by
    intro h; apply hdiag_f; rw [hfw, h]; exact Sym2.mk_isDiag_iff.2 rfl
  have hwf : w ∈ G.ends f := by rw [hfw]; exact Sym2.mem_mk_right u w
  have hfe : f ≠ e := fun h => heM₁ (h ▸ hfM₁)
  have hwv : w ≠ v := fun h => hvc ⟨f, hfM₁, h ▸ hwf⟩
  have hfM₂ : f ∉ M₂ := fun h => hfe (matching_uniq hM₂ h heM₂ huf hue)
  -- nodes covered by `M₁` only through `f`, by `M₂` only through `e`
  have hJ₂u : u ∈ J₂ → u ∈ J₁ := fun h => by
    by_contra h'
    exact h0 u h h' ⟨f, hfM₁, huf⟩
  by_cases hwJ₁ : w ∉ J₁
  · refine ⟨v, hvJ₂, hvJ₁, insert e (M₁.erase f), ?_, ?_, ?_⟩
    · exact Finset.insert_subset (Finset.mem_union_right _ heM₂)
        ((Finset.erase_subset _ _).trans Finset.subset_union_left)
    · refine matching_insert (matching_mono hM₁ (Finset.erase_subset _ _)) hdiag_e ?_
      intro x hx ⟨g, hg, hxg⟩
      rw [heu, Sym2.mem_iff] at hx
      have hgM₁ := Finset.mem_of_mem_erase hg
      rcases hx with rfl | rfl
      · exact hvc ⟨g, hgM₁, hxg⟩
      · exact Finset.ne_of_mem_erase hg (matching_uniq hM₁ hgM₁ hfM₁ hxg huf)
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨e, Finset.mem_insert_self _ _, hve⟩
      · by_cases hxu : x = u
        · exact ⟨e, Finset.mem_insert_self _ _, hxu ▸ hue⟩
        obtain ⟨g, hg, hxg⟩ := hJ₁ x hx
        have hgf : g ≠ f := by
          rintro rfl
          rw [hfw, Sym2.mem_iff] at hxg
          rcases hxg with rfl | rfl
          · exact hxu rfl
          · exact hwJ₁ hx
        exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hgf, hg⟩), hxg⟩
  push Not at hwJ₁
  -- recurse on `M₁ - f`, `M₂ - e`
  set J₁' := (J₁.erase u).erase w with hJ₁'d
  set J₂' := (J₂.erase v).erase u with hJ₂'d
  have hcard : J₁'.card < J₂'.card := by
    have h1 : J₁'.card + 1 + (if u ∈ J₁ then 1 else 0) = J₁.card := by
      have hw' : w ∈ J₁.erase u := Finset.mem_erase.2 ⟨hwu, hwJ₁⟩
      rw [hJ₁'d]
      rw [Finset.card_erase_of_mem hw']
      split_ifs with hu1
      · rw [Finset.card_erase_of_mem hu1]
        have := Finset.card_pos.2 ⟨u, hu1⟩
        have := Finset.card_pos.2 ⟨w, hw'⟩
        rw [Finset.card_erase_of_mem hu1] at this
        omega
      · rw [Finset.erase_eq_of_notMem hu1]
        have := Finset.card_pos.2 ⟨w, hwJ₁⟩
        omega
    have h2 : J₂'.card + 1 + (if u ∈ J₂ then 1 else 0) = J₂.card := by
      have hv' : v ∈ J₂ := hvJ₂
      rw [hJ₂'d]
      split_ifs with hu2
      · have hu2' : u ∈ J₂.erase v := Finset.mem_erase.2 ⟨huv, hu2⟩
        rw [Finset.card_erase_of_mem hu2', Finset.card_erase_of_mem hv']
        have := Finset.card_pos.2 ⟨u, hu2'⟩
        rw [Finset.card_erase_of_mem hv'] at this
        omega
      · have hu2' : u ∉ J₂.erase v := fun h => hu2 (Finset.mem_of_mem_erase h)
        rw [Finset.erase_eq_of_notMem hu2', Finset.card_erase_of_mem hv']
        have := Finset.card_pos.2 ⟨v, hv'⟩
        omega
    by_cases hu1 : u ∈ J₁ <;> by_cases hu2 : u ∈ J₂ <;> simp only [hu1, hu2, if_true,
      if_false] at h1 h2
    · omega
    · omega
    · exact absurd (hJ₂u hu2) hu1
    · omega
  have hJ₁' : ∀ x ∈ J₁', Cov G (M₁.erase f) x := by
    intro x hx
    have hxw := Finset.ne_of_mem_erase hx
    have hx' := Finset.mem_of_mem_erase hx
    have hxu := Finset.ne_of_mem_erase hx'
    obtain ⟨g, hg, hxg⟩ := hJ₁ x (Finset.mem_of_mem_erase hx')
    have hgf : g ≠ f := by
      rintro rfl
      rw [hfw, Sym2.mem_iff] at hxg
      rcases hxg with rfl | rfl
      · exact hxu rfl
      · exact hxw rfl
    exact ⟨g, Finset.mem_erase.2 ⟨hgf, hg⟩, hxg⟩
  have hJ₂' : ∀ x ∈ J₂', Cov G (M₂.erase e) x := by
    intro x hx
    have hxu := Finset.ne_of_mem_erase hx
    have hx' := Finset.mem_of_mem_erase hx
    have hxv := Finset.ne_of_mem_erase hx'
    obtain ⟨g, hg, hxg⟩ := hJ₂ x (Finset.mem_of_mem_erase hx')
    have hge : g ≠ e := by
      rintro rfl
      rw [heu, Sym2.mem_iff] at hxg
      rcases hxg with rfl | rfl
      · exact hxv rfl
      · exact hxu rfl
    exact ⟨g, Finset.mem_erase.2 ⟨hge, hg⟩, hxg⟩
  have hlt' : (M₂.erase e).card < n := by
    rw [Finset.card_erase_of_mem heM₂, ← hn]
    exact Nat.sub_lt (Finset.card_pos.2 ⟨e, heM₂⟩) one_pos
  obtain ⟨y, hyJ₂', hyJ₁', M', hM'sub, hM', hM'cov⟩ :=
    ih _ hlt' (M₁.erase f) (M₂.erase e) J₁' J₂' rfl
      (matching_mono hM₁ (Finset.erase_subset _ _))
      (matching_mono hM₂ (Finset.erase_subset _ _)) hJ₁' hJ₂' hcard
  have hyu : y ≠ u := Finset.ne_of_mem_erase hyJ₂'
  have hyJ₂ : y ∈ J₂ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyJ₂')
  have hyJ₁ : y ≠ w → y ∉ J₁ := fun hyw h =>
    hyJ₁' (Finset.mem_erase.2 ⟨hyw, Finset.mem_erase.2 ⟨hyu, h⟩⟩)
  have hsub : ∀ g ∈ M', (g ∈ M₁ ∧ g ≠ f) ∨ (g ∈ M₂ ∧ g ≠ e) := by
    intro g hg
    rcases Finset.mem_union.1 (hM'sub hg) with h | h
    · exact Or.inl ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h⟩
    · exact Or.inr ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h⟩
  have hnu : ¬ Cov G M' u := by
    rintro ⟨g, hg, hug⟩
    rcases hsub g hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (matching_uniq hM₁ h1 hfM₁ hug huf)
    · exact h2 (matching_uniq hM₂ h1 heM₂ hug hue)
  have hnv : ¬ Cov G M' v := by
    rintro ⟨g, hg, hvg⟩
    rcases hsub g hg with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hvc ⟨g, h1, hvg⟩
    · exact h2 (matching_uniq hM₂ h1 heM₂ hvg hve)
  have hcovJ₁' : ∀ x ∈ J₁, x ≠ u → x ≠ w → Cov G M' x := fun x hx hxu hxw =>
    hM'cov x (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxw, Finset.mem_erase.2 ⟨hxu, hx⟩⟩))
  have hcovy : Cov G M' y := hM'cov y (Finset.mem_insert_self _ _)
  have mono_cov : ∀ (g : E) x, Cov G M' x → Cov G (insert g M') x := fun g x ⟨h, hh, hxh⟩ =>
    ⟨h, Finset.mem_insert_of_mem hh, hxh⟩
  by_cases hcw : Cov G M' w
  · -- add `e`
    have hMe : G.IsMatching (insert e M') := by
      refine matching_insert hM' hdiag_e ?_
      intro x hx
      rw [heu, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hnv
      · exact hnu
    have hsubM : insert e M' ⊆ M₁ ∪ M₂ :=
      Finset.insert_subset (Finset.mem_union_right _ heM₂)
        (hM'sub.trans (Finset.union_subset_union (Finset.erase_subset _ _)
          (Finset.erase_subset _ _)))
    have hcovJ₁ : ∀ x ∈ J₁, Cov G (insert e M') x := by
      intro x hx
      by_cases hxu : x = u
      · exact ⟨e, Finset.mem_insert_self _ _, hxu ▸ hue⟩
      by_cases hxw : x = w
      · exact mono_cov e x (hxw ▸ hcw)
      exact mono_cov e x (hcovJ₁' x hx hxu hxw)
    by_cases hyw : y = w
    · refine ⟨v, hvJ₂, hvJ₁, insert e M', hsubM, hMe, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨e, Finset.mem_insert_self _ _, hve⟩
      · exact hcovJ₁ x hx
    · refine ⟨y, hyJ₂, hyJ₁ hyw, insert e M', hsubM, hMe, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact mono_cov e x hcovy
      · exact hcovJ₁ x hx
  · -- add `f`
    have hyw : y ≠ w := fun h => hcw (h ▸ hcovy)
    refine ⟨y, hyJ₂, hyJ₁ hyw, insert f M', ?_, ?_, ?_⟩
    · exact Finset.insert_subset (Finset.mem_union_left _ hfM₁)
        (hM'sub.trans (Finset.union_subset_union (Finset.erase_subset _ _)
          (Finset.erase_subset _ _)))
    · refine matching_insert hM' hdiag_f ?_
      intro x hx
      rw [hfw, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hnu
      · exact hcw
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact mono_cov f x hcovy
      by_cases hxu : x = u
      · exact ⟨f, Finset.mem_insert_self _ _, hxu ▸ huf⟩
      by_cases hxw : x = w
      · exact ⟨f, Finset.mem_insert_self _ _, hxw ▸ hwf⟩
      exact mono_cov f x (hcovJ₁' x hx hxu hxw)

end CombOpt.MatroidPolytope.MatchingAug

open CombOpt.MatroidPolytope CombOpt.MatroidPolytope.MatchingAug in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : CombOpt.MatroidPolytope.Graph V E) :
    CombOpt.MatroidPolytope.IsMatroid G.matchingIndep := by
  classical
  refine ⟨⟨⟨∅, ⟨fun e he => absurd he (Finset.notMem_empty e),
    fun e he => absurd he (Finset.notMem_empty e)⟩, fun v hv => absurd hv (Finset.notMem_empty v)⟩,
    fun A B hAB ⟨M, hM, hcov⟩ => ⟨M, hM, fun v hv => hcov v (hAB hv)⟩⟩, ?_⟩
  have key : ∀ A J₁ J₂ : Finset V, IsBasisOf G.matchingIndep A J₁ →
      IsBasisOf G.matchingIndep A J₂ → ¬ J₁.card < J₂.card := by
    intro A J₁ J₂ ⟨hA₁, ⟨M₁, hM₁, hc₁⟩, hmax⟩ ⟨hA₂, ⟨M₂, hM₂, hc₂⟩, _⟩ hlt
    obtain ⟨y, hy, hyJ, M, -, hM, hcov⟩ :=
      aug (G := G) M₂.card M₁ M₂ J₁ J₂ rfl hM₁ hM₂ hc₁ hc₂ hlt
    have := hmax (insert y J₁) (Finset.subset_insert _ _)
      (Finset.insert_subset (hA₂ hy) hA₁) ⟨M, hM, hcov⟩
    exact hyJ (this ▸ Finset.mem_insert_self y J₁)
  intro A J₁ J₂ h₁ h₂
  have a := key A J₁ J₂ h₁ h₂
  have b := key A J₂ J₁ h₂ h₁
  omega
