-- Prove2me | solution 1 for SPGT.S14.cube_of_double_diamond
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:42.554009+00:00
-- url     : https://prove2.me/submissions/e3be4a40-7958-46f4-9d86-1894074db882

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
open StrongPerfectGraph.Main SPGT SPGT.S14
namespace S14C1
variable {V : Type*}
theorem two_split {p q : V} {X : Set V} (hX : X ⊆ {p, q}) (hne : X.Nonempty)
    (hc : ({p, q} \ X).Nonempty) : (p ∈ X ∧ q ∉ X) ∨ (q ∈ X ∧ p ∉ X) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy1, hy2⟩ := hc
  rcases hX hx with rfl | rfl <;> rcases hy1 with rfl | rfl
  · exact absurd hx hy2
  · exact Or.inl ⟨hx, hy2⟩
  · exact Or.inr ⟨hx, hy2⟩
  · exact absurd hx hy2
theorem sqconn_two (G : SimpleGraph V) {p q r s : V} (hpq : p ≠ q) (hrs : r ≠ s)
    (h1 : IsSquare G {p, q} {r, s} p r s q) (h2 : IsSquare G {p, q} {r, s} q s r p) :
    IsSquareConnected G {p, q} {r, s} := by
  refine ⟨⟨p, by simp, q, by simp, hpq⟩, ⟨r, by simp, s, by simp, hrs⟩, ?_, ?_⟩
  · intro X hX hne hc
    rcases two_split hX hne hc with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨p, r, s, q, h1, h, h'⟩
    · exact ⟨q, s, r, p, h2, h, h'⟩
  · intro X hX hne hc
    rcases two_split hX hne hc with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨p, r, s, q, h1, h, h'⟩
    · exact ⟨q, s, r, p, h2, h, h'⟩
theorem dd_cube (G : SimpleGraph V) (f : Fin 4 ⊕ Fin 4 → V) (hf : Function.Injective f)
    (hA : ∀ x y, G.Adj (f x) (f y) ↔ DDAdj x y) :
    IsCube G {f (.inl 0), f (.inl 1)} {f (.inr 0), f (.inr 1)} {f (.inl 2), f (.inl 3)}
      {f (.inr 2), f (.inr 3)} := by
  have adj : ∀ x y, DDAdj x y → G.Adj (f x) (f y) := fun x y h => (hA x y).2 h
  have nadj : ∀ x y, ¬ DDAdj x y → ¬ G.Adj (f x) (f y) := fun x y h h' => h ((hA x y).1 h')
  have cadj : ∀ x y, x ≠ y → ¬ DDAdj x y → Gᶜ.Adj (f x) (f y) := fun x y hxy h =>
    (G.compl_adj _ _).2 ⟨hf.ne hxy, nadj x y h⟩
  have ncadj : ∀ x y, DDAdj x y → ¬ Gᶜ.Adj (f x) (f y) := fun x y h h' =>
    ((G.compl_adj _ _).1 h').2 (adj x y h)
  have ne : ∀ x y, x ≠ y → f x ≠ f y := fun x y h => hf.ne h
  refine ⟨Set.insert_nonempty _ _, Set.insert_nonempty _ _, Set.insert_nonempty _ _,
    Set.insert_nonempty _ _, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [Set.disjoint_iff]; rintro x ⟨h1, h2⟩
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
       rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
         exact ne _ _ (by decide) h)
    | (intro x hx y hy
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
       rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
         first
           | exact adj _ _ (by simp [DDAdj])
           | exact nadj _ _ (by simp [DDAdj]))
    | skip
  · apply sqconn_two G (ne _ _ (by decide)) (ne _ _ (by decide))
    · exact ⟨by simp, by simp, by simp, by simp, adj _ _ (by simp [DDAdj]),
        adj _ _ (by simp [DDAdj]), adj _ _ (by simp [DDAdj]), adj _ _ (by simp [DDAdj]),
        nadj _ _ (by simp [DDAdj]), nadj _ _ (by simp [DDAdj])⟩
    · exact ⟨by simp, by simp, by simp, by simp, adj _ _ (by simp [DDAdj]),
        adj _ _ (by simp [DDAdj]), adj _ _ (by simp [DDAdj]), adj _ _ (by simp [DDAdj]),
        nadj _ _ (by simp [DDAdj]), nadj _ _ (by simp [DDAdj])⟩
  · 
    have h1 : IsSquare Gᶜ {f (.inl 2), f (.inl 3)} {f (.inr 2), f (.inr 3)}
        (f (.inl 2)) (f (.inr 3)) (f (.inr 2)) (f (.inl 3)) :=
      ⟨by simp, by simp, by simp, by simp, cadj _ _ (by decide) (by simp [DDAdj]),
        cadj _ _ (by decide) (by simp [DDAdj]), cadj _ _ (by decide) (by simp [DDAdj]),
        cadj _ _ (by decide) (by simp [DDAdj]),
        ncadj _ _ (by simp [DDAdj]), ncadj _ _ (by simp [DDAdj])⟩
    have h2 : IsSquare Gᶜ {f (.inl 2), f (.inl 3)} {f (.inr 2), f (.inr 3)}
        (f (.inl 3)) (f (.inr 2)) (f (.inr 3)) (f (.inl 2)) :=
      ⟨by simp, by simp, by simp, by simp, cadj _ _ (by decide) (by simp [DDAdj]),
        cadj _ _ (by decide) (by simp [DDAdj]), cadj _ _ (by decide) (by simp [DDAdj]),
        cadj _ _ (by decide) (by simp [DDAdj]),
        ncadj _ _ (by simp [DDAdj]), ncadj _ _ (by simp [DDAdj])⟩
    refine ⟨⟨f (.inl 2), by simp, f (.inl 3), by simp, ne _ _ (by decide)⟩,
      ⟨f (.inr 2), by simp, f (.inr 3), by simp, ne _ _ (by decide)⟩, ?_, ?_⟩
    · intro X hX hne hc
      rcases two_split hX hne hc with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨_, _, _, _, h1, h, h'⟩
      · exact ⟨_, _, _, _, h2, h, h'⟩
    · intro X hX hne hc
      rcases two_split hX hne hc with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨_, _, _, _, h2, h, h'⟩
      · exact ⟨_, _, _, _, h1, h, h'⟩
end S14C1
namespace S14C1
variable {V : Type*}
theorem ncard_le_card [Fintype V] (S : Set V) : S.ncard ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)
theorem exists_maximal [Fintype V] (G : SimpleGraph V) :
    ∀ n : ℕ, ∀ A B C D : Set V, IsCube G A B C D →
      4 * Fintype.card V - (A.ncard + B.ncard + C.ncard + D.ncard) ≤ n →
      ∃ A' B' C' D' : Set V, IsMaximalCube G A' B' C' D' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B C D hK hn
    by_cases hmax : IsMaximalCube G A B C D
    · exact ⟨A, B, C, D, hmax⟩
    · have : ∃ A' B' C' D', IsCube G A' B' C' D' ∧ A ⊆ A' ∧ B ⊆ B' ∧ C ⊆ C' ∧ D ⊆ D' ∧
          ¬ (A = A' ∧ B = B' ∧ C = C' ∧ D = D') := by
        by_contra hc
        apply hmax
        refine ⟨hK, fun A' B' C' D' h1 h2 h3 h4 h5 => ?_⟩
        by_contra h6
        exact hc ⟨A', B', C', D', h1, h2, h3, h4, h5, h6⟩
      obtain ⟨A', B', C', D', hK', h2, h3, h4, h5, h6⟩ := this
      have l1 := Set.ncard_le_ncard h2 (Set.toFinite _)
      have l2 := Set.ncard_le_ncard h3 (Set.toFinite _)
      have l3 := Set.ncard_le_ncard h4 (Set.toFinite _)
      have l4 := Set.ncard_le_ncard h5 (Set.toFinite _)
      have hlt : A.ncard + B.ncard + C.ncard + D.ncard <
          A'.ncard + B'.ncard + C'.ncard + D'.ncard := by
        by_cases e1 : A = A'
        · by_cases e2 : B = B'
          · by_cases e3 : C = C'
            · have e4 : D ≠ D' := fun e => h6 ⟨e1, e2, e3, e⟩
              have := Set.ncard_lt_ncard (lt_of_le_of_ne h5 e4) (Set.toFinite _)
              omega
            · have := Set.ncard_lt_ncard (lt_of_le_of_ne h4 e3) (Set.toFinite _)
              omega
          · have := Set.ncard_lt_ncard (lt_of_le_of_ne h3 e2) (Set.toFinite _)
            omega
        · have := Set.ncard_lt_ncard (lt_of_le_of_ne h2 e1) (Set.toFinite _)
          omega
      have b1 := ncard_le_card A'
      have b2 := ncard_le_card B'
      have b3 := ncard_le_card C'
      have b4 := ncard_le_card D'
      exact ih _ (by omega) A' B' C' D' hK' le_rfl
theorem cube_of_dd [Fintype V] (G : SimpleGraph V) (hD : ContainsDoubleDiamond G) :
    ∃ A B C D : Set V, IsMaximalCube G A B C D := by
  obtain ⟨f, hf, hA⟩ := hD
  exact exists_maximal G _ _ _ _ _ (dd_cube G f hf hA) le_rfl
end S14C1
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hD : ContainsDoubleDiamond G) : ∃ A B C D : Set V, IsMaximalCube G A B C D :=
  S14C1.cube_of_dd G hD
