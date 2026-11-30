-- Prove2me | solution 1 for CombOpt.MatroidIntersection.contraction
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:12:21.757244+00:00
-- url     : https://prove2.me/submissions/5f8d21f2-f800-4054-8adf-607d2d6b5600

import Mathlib
import Definitions.hex_2a.hex_12.Def_CombOpt_MatroidIntersection_Matroid
import Definitions.hex_da.hex_da.Def_CombOpt_MatroidIntersection_rank
import Definitions.hex_cb.hex_ce.Def_CombOpt_MatroidIntersection_contractIndep

/-!
Informal proof. Write `X↑ ⊆ S` for a set `X ⊆ S' = S \ B`; `X↑` is disjoint from `B`, and
`J ⊆ B` is a basis of `B`.

Key step. If `X` is a basis of `A` in `I'` (maximal with `X↑ ∪ J` independent), then `X↑ ∪ J`
is a basis of `A↑ ∪ B` in `M`. Let `X↑ ∪ J ⊆ Y ⊆ A↑ ∪ B` with `Y` independent. The part of `Y`
in `B` is independent and contains `J`, so it equals `J`. The part outside `B` is `X'↑` for some
`X' ⊆ A` with `X ⊆ X'` and `X'↑ ∪ J = Y` independent, so `X' = X` and `Y = X↑ ∪ J`.

(M0) is `J` independent, (M1) is inherited. (M2) and the rank formula: a basis `X` of `A` in `I'`
gives a basis `X↑ ∪ J` of `A↑ ∪ B`, of size `|X| + |J|`, and `|J| = r(B)`; by (M2) for `M` all
these sizes are `r(A↑ ∪ B)`, so `|X| = r(A↑ ∪ B) − r(B)` for every basis `X` of `A`.

Independence of `J`: let `X↑ ∪ J` be independent and `J₀` another basis of `B`. `X` is a basis
of itself in `I'`, so `X↑ ∪ J` is a basis of `X↑ ∪ B`. Extend `J₀` to a basis `Z` of `X↑ ∪ B`.
Its part in `B` is `J₀`, so `Z ⊆ X↑ ∪ J₀`; and `|Z| = |X| + |J| = |X| + |J₀| = |X↑ ∪ J₀|`, so
`Z = X↑ ∪ J₀` is independent.
-/

open EdmondsPartition.Main CombOpt.MatroidIntersection

section
universe u_1

theorem exists_isMaxIndepIn_superset {S : Type u_1} [DecidableEq S] (Indep : Finset S → Prop)
    {I A : Finset S} (hI : Indep I) (hIA : I ⊆ A) : ∃ B, I ⊆ B ∧ IsMaxIndepIn Indep A B := by
  classical
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image
    (A.powerset.filter (fun K => I ⊆ K ∧ Indep K)) Finset.card ⟨I, by simp [hIA, hI]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hK hmax
  refine ⟨K, hK.2.1, hK.1, hK.2.2, fun J hKJ hJA hJ => ?_⟩
  exact (Finset.eq_of_subset_of_card_le hKJ (hmax J ⟨hJA, hK.2.1.trans hKJ, hJ⟩)).symm

theorem ct_rank_eq_card {S : Type u_1} [DecidableEq S] (Indep : Finset S → Prop)
    (hax : Axiom2 Indep) {A B : Finset S} (hB : IsMaxIndepIn Indep A B) :
    rank Indep A = B.card := by
  classical
  unfold rank
  refine le_antisymm (Finset.sup_le fun J hJ => ?_) (Finset.le_sup ?_)
  · rw [Finset.mem_filter] at hJ
    exact (hax _ _ _ hJ.2 hB).le
  · rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hB.1, hB⟩

theorem ct_card {S : Type u_1} [DecidableEq S] {B J : Finset S} (hJB : J ⊆ B)
    (X : Finset {x : S // x ∉ B}) :
    (X.map (Function.Embedding.subtype _) ∪ J).card = X.card + J.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx hxJ
  simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2 (hJB hxJ)

theorem ct_filter {S : Type u_1} [Fintype S] [DecidableEq S] (M : CombOpt.MatroidIntersection.Matroid S)
    {B J Y : Finset S} (hJ : IsMaxIndepIn M.Indep B J) (hJY : J ⊆ Y) (hY : M.Indep Y) :
    Y.filter (· ∈ B) = J :=
  hJ.2.2 _ (fun _ hx => Finset.mem_filter.2 ⟨hJY hx, hJ.1 hx⟩) (fun _ hx => (Finset.mem_filter.1 hx).2)
    (M.isMatroid.2.1 _ _ (Finset.filter_subset _ _) hY)

theorem ct_basis {S : Type u_1} [Fintype S] [DecidableEq S] (M : CombOpt.MatroidIntersection.Matroid S)
    {B J : Finset S} (hJ : IsMaxIndepIn M.Indep B J) (A X : Finset {x : S // x ∉ B})
    (hX : IsMaxIndepIn (contractIndep M.Indep B J) A X) :
    IsMaxIndepIn M.Indep (A.map (Function.Embedding.subtype _) ∪ B)
      (X.map (Function.Embedding.subtype _) ∪ J) := by
  refine ⟨Finset.union_subset_union (Finset.map_subset_map.2 hX.1) hJ.1, hX.2.1,
    fun Y hY1 hY2 hY => ?_⟩
  have hfilt := ct_filter M hJ (Finset.subset_union_right.trans hY1) hY
  set X' : Finset {x : S // x ∉ B} := Y.subtype (fun x => x ∉ B) with hX'
  have hX'map : X'.map (Function.Embedding.subtype _) = Y.filter (fun x => x ∉ B) :=
    Finset.subtype_map _
  have hYeq : Y = X'.map (Function.Embedding.subtype _) ∪ J := by
    rw [hX'map, ← hfilt, Finset.union_comm, Finset.filter_union_filter_not_eq]
  have hXX' : X ⊆ X' := by
    intro x hx
    rw [hX', Finset.mem_subtype]
    exact hY1 (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hx))
  have hX'A : X' ⊆ A := by
    intro x hx
    rw [hX', Finset.mem_subtype] at hx
    rcases Finset.mem_union.1 (hY2 hx) with h | h
    · simp only [Finset.mem_map, Function.Embedding.coe_subtype] at h
      obtain ⟨y, hy, hyx⟩ := h
      exact (Subtype.ext hyx : y = x) ▸ hy
    · exact absurd h x.2
  have hI' : contractIndep M.Indep B J X' := by
    show M.Indep (X'.map (Function.Embedding.subtype _) ∪ J)
    rw [← hYeq]
    exact hY
  rw [hYeq, hX.2.2 X' hXX' hX'A hI']

theorem ct_transfer {S : Type u_1} [Fintype S] [DecidableEq S] (M : CombOpt.MatroidIntersection.Matroid S)
    {B J J₀ : Finset S} (hJ : IsMaxIndepIn M.Indep B J) (hJ₀ : IsMaxIndepIn M.Indep B J₀)
    (X : Finset {x : S // x ∉ B}) (h : contractIndep M.Indep B J X) :
    contractIndep M.Indep B J₀ X := by
  have hax := M.isMatroid.2.2
  have hXX : IsMaxIndepIn (contractIndep M.Indep B J) X X :=
    ⟨Finset.Subset.refl _, h, fun Y h1 h2 _ => Finset.Subset.antisymm h2 h1⟩
  have hb := ct_basis M hJ X X hXX
  obtain ⟨Z, hJ₀Z, hZ⟩ := exists_isMaxIndepIn_superset M.Indep hJ₀.2.1
    (hJ₀.1.trans (Finset.subset_union_right (s₁ := X.map (Function.Embedding.subtype _))))
  have hcard := hax _ _ _ hZ hb
  have hJJ₀ := hax _ _ _ hJ₀ hJ
  have hfilt := ct_filter M hJ₀ hJ₀Z hZ.2.1
  have hZsub : Z ⊆ X.map (Function.Embedding.subtype _) ∪ J₀ := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_right _ (hfilt ▸ Finset.mem_filter.2 ⟨hx, hxB⟩)
    · rcases Finset.mem_union.1 (hZ.1 hx) with h' | h'
      · exact Finset.mem_union_left _ h'
      · exact absurd h' hxB
  have hle : (X.map (Function.Embedding.subtype _) ∪ J₀).card ≤ Z.card := by
    rw [hcard, ct_card hJ.1, ct_card hJ₀.1, hJJ₀]
  have hZeq := Finset.eq_of_subset_of_card_le hZsub hle
  show M.Indep (X.map (Function.Embedding.subtype _) ∪ J₀)
  rw [← hZeq]
  exact hZ.2.1

theorem solution {S : Type u_1} [Fintype S] [DecidableEq S] (M : CombOpt.MatroidIntersection.Matroid S)
    (B J : Finset S) (hJ : EdmondsPartition.Main.IsMaxIndepIn M.Indep B J) :
    CombOpt.MatroidIntersection.IsMatroid (CombOpt.MatroidIntersection.contractIndep M.Indep B J) ∧
    (∀ J₀ : Finset S, EdmondsPartition.Main.IsMaxIndepIn M.Indep B J₀ →
      CombOpt.MatroidIntersection.contractIndep M.Indep B J₀ =
        CombOpt.MatroidIntersection.contractIndep M.Indep B J) ∧
    ∀ A : Finset {x : S // x ∉ B},
      CombOpt.MatroidIntersection.rank (CombOpt.MatroidIntersection.contractIndep M.Indep B J) A +
          CombOpt.MatroidIntersection.rank M.Indep B =
        CombOpt.MatroidIntersection.rank M.Indep
          (A.map (Function.Embedding.subtype _) ∪ B) := by
  have hax := M.isMatroid.2.2
  have h0 : contractIndep M.Indep B J ∅ := by
    show M.Indep ((∅ : Finset {x : S // x ∉ B}).map (Function.Embedding.subtype _) ∪ J)
    simpa using hJ.2.1
  have hax' : Axiom2 (contractIndep M.Indep B J) := by
    intro A X X' hX hX'
    have := hax _ _ _ (ct_basis M hJ A X hX) (ct_basis M hJ A X' hX')
    rw [ct_card hJ.1, ct_card hJ.1] at this
    omega
  refine ⟨⟨h0, fun X' X hsub h => M.isMatroid.2.1 _ _
    (Finset.union_subset_union (Finset.map_subset_map.2 hsub) (Finset.Subset.refl _)) h, hax'⟩,
    fun J₀ hJ₀ => funext fun X => propext ⟨ct_transfer M hJ₀ hJ X, ct_transfer M hJ hJ₀ X⟩,
    fun A => ?_⟩
  obtain ⟨X, -, hX⟩ := exists_isMaxIndepIn_superset (contractIndep M.Indep B J) h0
    (Finset.empty_subset A)
  rw [ct_rank_eq_card _ hax' hX, ct_rank_eq_card _ hax hJ, ct_rank_eq_card _ hax (ct_basis M hJ A X hX),
    ct_card hJ.1]

end
