-- Prove2me | solution 1 for FlowAllocationGames.UnitRanking.clearing_isFeasible_greatest
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:22:59.09631+00:00
-- url     : https://prove2.me/submissions/ed7b8639-bbee-441b-80ea-e924672208ae

import Mathlib
import Definitions.hex_3a.hex_bd.Def_FlowAllocationGames_UnitRanking_Game
import Definitions.hex_74.hex_07.Def_FlowAllocationGames_UnitRanking_Profile
import Definitions.hex_a3.hex_34.Def_FlowAllocationGames_UnitRanking_IsMonotoneProfile
import Definitions.hex_c1.hex_0f.Def_FlowAllocationGames_UnitRanking_IsFeasible
import Definitions.hex_85.hex_e9.Def_FlowAllocationGames_UnitRanking_clearing

namespace FlowAllocationGames.UnitRanking.ClearingAux

variable {n m : ℕ} (Γ : Game n m) (a : Profile m)

/-- One step of the fixed-point map. -/
def F (f : Fin m → ℕ) : Fin m → ℕ := fun e => a e (supply Γ f (Γ.tail e))

lemma supply_mono {f g : Fin m → ℕ} (h : f ≤ g) (v : Fin n) : supply Γ f v ≤ supply Γ g v := by
  unfold supply inFlow
  exact Nat.add_le_add_left (Finset.sum_le_sum fun e _ => h e) _

lemma F_mono (ha : IsMonotoneProfile Γ a) {f g : Fin m → ℕ} (h : f ≤ g) : F Γ a f ≤ F Γ a g :=
  fun e => ha.2.2 e (supply_mono Γ h _)

/-- Iterates from the capacity vector. -/
def it : ℕ → Fin m → ℕ
  | 0 => Γ.c
  | k + 1 => F Γ a (it k)

lemma it_succ_le (ha : IsMonotoneProfile Γ a) : ∀ k, it Γ a (k + 1) ≤ it Γ a k
  | 0 => fun e => ha.1 e _
  | k + 1 => F_mono Γ a ha (it_succ_le ha k)

lemma le_it (ha : IsMonotoneProfile Γ a) (f : Fin m → ℕ) (hf : IsFeasible Γ a f) :
    ∀ k, f ≤ it Γ a k
  | 0 => fun e => by rw [hf e]; exact ha.1 e _
  | k + 1 => by
    have : f = F Γ a f := funext fun e => hf e
    rw [this]; exact F_mono Γ a ha (le_it ha f hf k)

lemma exists_fix (ha : IsMonotoneProfile Γ a) : ∃ k, it Γ a (k + 1) = it Γ a k := by
  by_contra hcon
  push_neg at hcon
  have key : ∀ k, ∑ e, it Γ a k e + k ≤ ∑ e, Γ.c e := by
    intro k
    induction k with
    | zero => simp [it]
    | succ k ih =>
      have hle := it_succ_le Γ a ha k
      have hlt : ∑ e, it Γ a (k + 1) e < ∑ e, it Γ a k e := by
        apply Finset.sum_lt_sum (fun e _ => hle e)
        by_contra hh
        push_neg at hh
        exact hcon k (funext fun e => le_antisymm (hle e) (hh e (Finset.mem_univ e)))
      omega
  have := key (∑ e, Γ.c e + 1)
  omega

theorem main (ha : IsMonotoneProfile Γ a) :
    IsFeasible Γ a (clearing Γ a) ∧ ∀ f, IsFeasible Γ a f → f ≤ clearing Γ a := by
  obtain ⟨k, hk⟩ := exists_fix Γ a ha
  set g := it Γ a k with hg
  have hgf : IsFeasible Γ a g := fun e => by
    have := congrFun hk e
    rw [← this]; rfl
  have hcl : clearing Γ a = g := by
    funext e
    unfold clearing
    apply le_antisymm
    · apply csSup_le (⟨g e, g, hgf, rfl⟩ : Set.Nonempty {k | ∃ f, IsFeasible Γ a f ∧ f e = k})
      rintro _ ⟨f, hf, rfl⟩
      exact le_it Γ a ha f hf k e
    · refine le_csSup (⟨Γ.c e, ?_⟩ : BddAbove {k | ∃ f, IsFeasible Γ a f ∧ f e = k})
        ⟨g, hgf, rfl⟩
      rintro _ ⟨f, hf, rfl⟩
      rw [hf e]; exact ha.1 e _
  rw [hcl]
  exact ⟨hgf, fun f hf => le_it Γ a ha f hf k⟩

end FlowAllocationGames.UnitRanking.ClearingAux

open FlowAllocationGames.UnitRanking

theorem solution {n m : ℕ} (Γ : Game n m) (a : Profile m)
    (ha : IsMonotoneProfile Γ a) :
    IsFeasible Γ a (clearing Γ a) ∧ ∀ f, IsFeasible Γ a f → f ≤ clearing Γ a :=
  ClearingAux.main Γ a ha
