-- Prove2me | solution 1 for LocalBreadth.corollary_5_10
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:29:38.482618+00:00
-- url     : https://prove2.me/submissions/2cbb42ee-a9f7-495b-bc7d-28d1765fcd14

import Definitions.hex_cb.hex_95.Def_LocalBreadth_History
import Definitions.hex_42.hex_30.Def_LocalBreadth_bComb
import Definitions.hex_75.hex_63.Def_LocalBreadth_IsSafe

open LocalBreadth

private theorem score_nonneg (n : ℕ) (c : List (Set ℤ)) : 0 ≤ cScore n c := by
  unfold cScore
  refine Real.iSup_nonneg fun _ => Real.iInf_nonneg fun _ => ?_
  unfold pScore
  positivity

private theorem paths_nonempty (T : ObsTree) : T.paths.Nonempty := by
  induction T with
  | leaf L => exact ⟨[L], by simp [ObsTree.paths]⟩
  | node L children ih =>
    obtain ⟨p, hp⟩ := ih 0
    exact ⟨L :: p, ⟨0, p, hp, rfl⟩⟩

private theorem path_eq_label_cons_tail {T : ObsTree} {p : List (Set ℤ)}
    (hp : p ∈ T.paths) : p = T.label :: p.tail := by
  cases T with
  | leaf L =>
    have hp' : p = [L] := by simpa [ObsTree.paths] using hp
    subst p
    rfl
  | node L children =>
    obtain ⟨_, _, _, rfl⟩ := hp
    rfl

private theorem single_safe {X : Set (Set ℤ)} {A : Set ℤ} {n : ℕ} {q : ℝ}
    (hq : q < bComb X n A) : IsSafe X n q [A] := by
  rintro ⟨T, hAdm, hRoot, hLeaves⟩
  have hRoot' : T.label = A := by simpa using hRoot
  let score (S : {S : ObsTree // S.Admissible X ∧ S.label = A}) : ℝ :=
    ⨆ p : {p // p ∈ S.1.paths}, cScore n p.1
  have hLower : BddBelow (Set.range score) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨S, rfl⟩
    exact Real.iSup_nonneg fun p => score_nonneg n p.1
  have hTree : score ⟨T, hAdm, hRoot'⟩ ≤ q := by
    obtain ⟨p, hp⟩ := paths_nonempty T
    let : Nonempty {p // p ∈ T.paths} := ⟨⟨p, hp⟩⟩
    refine ciSup_le (fun p => ?_)
    have heq : p.1 = A :: p.1.tail :=
      (path_eq_label_cons_tail p.2).trans (congrArg (· :: p.1.tail) hRoot')
    simpa only [List.singleton_append, ← heq] using hLeaves p.1 p.2
  exact (not_le_of_gt hq) ((ciInf_le hLower ⟨T, hAdm, hRoot'⟩).trans hTree)

private theorem score_gt_of_safe {X : Set (Set ℤ)} {n : ℕ} {q : ℝ} {c : List (Set ℤ)}
    (hEnd : c.getLastD ∅ ∈ X) (hSafe : IsSafe X n q c) : q < cScore n c := by
  by_contra! hScore
  apply hSafe
  refine ⟨.leaf (c.getLastD ∅), hEnd, rfl, ?_⟩
  intro p hp
  have hp' : p = [c.getLastD ∅] := by simpa [ObsTree.paths] using hp
  simpa [hp'] using hScore

private theorem protected_of_safe {X : Set (Set ℤ)} {n : ℕ} {q : ℝ} {c : List (Set ℤ)}
    (hEnd : c.getLastD ∅ ∈ X) (hSafe : IsSafe X n q c) :
    ∃ F : Finset ℤ, IsProtectedSet X n q c F := by
  classical
  by_contra noProtection
  let M := c.getLastD ∅
  let Evidence := {F : Finset ℤ // (F : Set ℤ) ⊆ M}
  have badSubtree (F : Evidence) :
      ∃ T : ObsTree, T.Admissible X ∧ T.label ⊂ M ∧ (F.1 : Set ℤ) ⊆ T.label ∧
        ∀ p ∈ T.paths, cScore n (c ++ p) ≤ q := by
    have badExtension : ∃ L ∈ X, L ⊂ M ∧ (F.1 : Set ℤ) ⊆ L ∧
        IsUnsafe X n q (c ++ [L]) := by
      by_contra noExtension
      apply noProtection
      refine ⟨F.1, F.2, ?_⟩
      intro L hL hProper hContains hUnsafe
      exact noExtension ⟨L, hL, hProper, hContains, hUnsafe⟩
    obtain ⟨L, _, hProper, hContains, T, hAdm, hRoot, hLeaves⟩ := badExtension
    have hRoot' : T.label = L := by simpa using hRoot
    refine ⟨T, hAdm, hRoot' ▸ hProper, hRoot' ▸ hContains, ?_⟩
    intro p hp
    rw [path_eq_label_cons_tail hp, hRoot']
    simpa only [List.append_assoc, List.singleton_append] using hLeaves p hp
  let : Nonempty Evidence := ⟨⟨∅, by simp⟩⟩
  obtain ⟨enumerate, hEnumerate⟩ := exists_surjective_nat Evidence
  choose T hAdm hProper hContains hLeaves using badSubtree
  apply hSafe
  refine ⟨.node M (T ∘ enumerate), ?_, rfl, ?_⟩
  · refine ⟨hEnd, fun i => ⟨hProper (enumerate i), hAdm (enumerate i)⟩, ?_⟩
    intro F hF
    obtain ⟨i, hi⟩ := hEnumerate ⟨F, hF⟩
    exact ⟨i, by simpa only [Function.comp_apply, hi] using hContains (⟨F, hF⟩ : Evidence)⟩
  · intro p hp
    obtain ⟨i, p', hp', rfl⟩ := hp
    exact hLeaves (enumerate i) p' hp'

private theorem history_end_mem {X : Set (Set ℤ)} (H : History X) :
    H.chain.getLastD ∅ ∈ X := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast H.ne_nil]
  exact H.mem _ (List.getLast_mem H.ne_nil)

theorem solution (X : Set (Set ℤ)) (_hne : X.Nonempty) (_hc : X.Countable)
    (_hinf : ∀ L ∈ X, L.Infinite) (A : Set ℤ) (_hA : A ∈ X) (n : ℕ) (_hn : 1 ≤ n)
    (q : ℝ) (hq : q < bComb X n A) :
    IsSafe X n q [A] ∧
    (∀ H : History X, H.first = A → IsSafe X n q H.chain → q < cScore n H.chain) ∧
    (∀ H : History X, H.first = A → IsSafe X n q H.chain →
      ∃ F : Finset ℤ, IsProtectedSet X n q H.chain F) := by
  exact ⟨single_safe hq, fun H _ => score_gt_of_safe (history_end_mem H),
    fun H _ => protected_of_safe (history_end_mem H)⟩
