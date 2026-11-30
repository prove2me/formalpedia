-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.isCompact_KS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:38:24.552499+00:00
-- url     : https://prove2.me/submissions/12b36227-d2d2-4525-94dc-bc0e0e7dabe2

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution {q : ℕ} (A : Fin (q + 1) → V →L[ℝ] V) {B : Set V} (hB : IsCompact B) :
    IsCompact (KS A B) := by
  have hSc : IsClosed {τ : Fin (q + 1) → ℝ | (∀ j, 0 ≤ τ j) ∧ ∑ j, τ j = 1} := by
    simp only [Set.setOf_and, Set.setOf_forall]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (continuous_finset_sum _ fun j _ => continuous_apply j) continuous_const)
  have hS : IsCompact {τ : Fin (q + 1) → ℝ | (∀ j, 0 ≤ τ j) ∧ ∑ j, τ j = 1} := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin (q + 1) => isCompact_Icc (a := (0:ℝ)) (b := 1)) hSc ?_
    intro τ hτ j _
    refine ⟨hτ.1 j, ?_⟩
    calc τ j ≤ ∑ i, τ i := Finset.single_le_sum (fun i _ => hτ.1 i) (Finset.mem_univ j)
      _ = 1 := hτ.2
  have hK : KS A B = (fun p : (Fin (q + 1) → ℝ) × (Fin (q + 1) → V) => ∑ j, p.1 j • A j (p.2 j)) ''
      ({τ : Fin (q + 1) → ℝ | (∀ j, 0 ≤ τ j) ∧ ∑ j, τ j = 1} ×ˢ Set.univ.pi fun _ => B) := by
    ext p
    constructor
    · rintro ⟨τ, h0, h1, y, hy, rfl⟩
      exact ⟨(τ, y), ⟨⟨h0, h1⟩, fun j _ => hy j⟩, rfl⟩
    · rintro ⟨⟨τ, y⟩, ⟨⟨h0, h1⟩, hy⟩, rfl⟩
      exact ⟨τ, h0, h1, y, fun j => hy j (Set.mem_univ j), rfl⟩
  rw [hK]
  refine (hS.prod (isCompact_univ_pi fun _ => hB)).image ?_
  refine continuous_finset_sum _ fun j _ => ?_
  exact ((continuous_apply j).comp continuous_fst).smul
    ((A j).continuous.comp ((continuous_apply j).comp continuous_snd))
end PositivityTheory.KB.LocalOverlapAverage.SimpM
