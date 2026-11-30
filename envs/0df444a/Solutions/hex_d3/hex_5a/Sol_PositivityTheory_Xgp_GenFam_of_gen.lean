-- Prove2me | solution 1 for PositivityTheory.Xgp.GenFam.of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:31:38.739887+00:00
-- url     : https://prove2.me/submissions/232d4bd3-f141-4082-9cd7-7aed4af42a05

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_a0.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AdjoinLow
import Theorems.hex_6c.hex_d1.Thm_PositivityTheory_Xgp_GenFam_adjoin_low

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.GenFam
variable {G : Type} [Field G] {S : Type} {r : S → ℕ}
variable {Ω : Type} [Field Ω] [Algebra Ω G]
namespace PositivityTheory.Xgp.GenFam
theorem _root_.solution [Finite S] {u v : ∀ s, Matrix (Fin (r s)) (Fin (r s)) G} (hu : IsGenFam Ω G u)
    (h1 : ∀ s a, v s a a = 1) (h0 : ∀ s a b, a < b → v s a b = 0)
    (h : ∀ s a b, u s a b ∈
      IntermediateField.adjoin Ω (Set.range fun q : Σ σ, Fin (r σ) × Fin (r σ) => v q.1 q.2.1 q.2.2)) :
    IsGenFam Ω G v := by
  have htop : IntermediateField.adjoin Ω (Set.range fun q : Σ σ, Fin (r σ) × Fin (r σ) => v q.1 q.2.1 q.2.2) = ⊤ := by
    rw [eq_top_iff, ← hu.2.2.2]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨q, rfl⟩
    exact h _ _ _
  refine ⟨h1, h0, ?_, htop⟩
  rw [adjoin_low Ω v h1 h0] at htop
  haveI : Algebra.IsAlgebraic (Algebra.adjoin Ω (Set.range
      fun q : Σ σ, {lk : Fin (r σ) × Fin (r σ) // lk.2 < lk.1} => v q.1 q.2.1.1 q.2.1.2)) G := by
    refine IntermediateField.isAlgebraic_adjoin_iff_top.1 ⟨fun x => ?_⟩
    exact isAlgebraic_algebraMap (⟨x, by rw [htop]; trivial⟩ : IntermediateField.adjoin Ω _)
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω _ hu.2.2.1.cardinalMk_le_trdeg).1
end PositivityTheory.Xgp.GenFam
