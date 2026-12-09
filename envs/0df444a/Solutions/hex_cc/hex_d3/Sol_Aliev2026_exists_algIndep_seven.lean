-- Prove2me | solution 1 for Aliev2026.exists_algIndep_seven
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:11:26.864764+00:00
-- url     : https://prove2.me/submissions/68360452-2166-413b-b968-9eaeb5c11344

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib
open Aliev2026

theorem solution : ∃ t : Fin 7 → ℝ, AlgebraicIndependent ℚ t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hinf : s.Infinite := by
    intro hfin
    have : Finite s := hfin.to_subtype
    have := hs.isAlgebraic
    have hc : Countable (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) := by
      rw [Algebra.adjoin_range_eq_range_aeval ℚ ((↑) : s → ℝ)]
      have : ((MvPolynomial.aeval (R := ℚ) ((↑) : s → ℝ)).range : Set ℝ).Countable := by
        rw [AlgHom.coe_range]
        have hcp : Countable (MvPolynomial s ℚ) := by
          rw [← Cardinal.mk_le_aleph0_iff]
          refine (MvPolynomial.cardinalMk_le_max).trans ?_
          simp only [sup_le_iff]
          exact ⟨⟨Cardinal.mk_le_aleph0, Cardinal.mk_le_aleph0⟩, le_rfl⟩
        exact Set.countable_range _
      exact this.to_subtype
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ
    rw [max_eq_right (Cardinal.mk_le_aleph0_iff.mpr hc), Cardinal.mk_real] at h1
    exact absurd h1 (not_le.mpr Cardinal.aleph0_lt_continuum)
  refine ⟨fun i => ((hinf.natEmbedding s (i : ℕ)) : ℝ), ?_⟩
  exact hs.1.comp (fun i : Fin 7 => hinf.natEmbedding s (i : ℕ))
    ((hinf.natEmbedding s).injective.comp Fin.val_injective)


