-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.exists_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:13.005933+00:00
-- url     : https://prove2.me/submissions/e2e29081-d456-4750-8966-1bb3de4fc705

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {P V Q : Type*} [AddCommGroup P] [AddCommGroup V] [AddCommGroup Q] (K : AddSubgroup P)
    (g : V →+ P) (mk : V →+ Q) (hmk : Function.Surjective mk) (h1 : ∀ x, ∃ w, x - g w ∈ K)
    (h2 : ∀ w, g w ∈ K ↔ mk w = 0) :
    ∃ π : P →+ Q, Function.Surjective π ∧ ∀ x, π x = 0 ↔ x ∈ K := by
  choose c hc using h1
  have hadd : ∀ x y, mk (c (x + y)) = mk (c x) + mk (c y) := fun x y => by
    rw [← sub_eq_zero, ← map_add, ← map_sub, ← h2, map_sub, map_add]
    have := K.sub_mem (K.add_mem (hc x) (hc y)) (hc (x + y))
    have e : g (c (x + y)) - (g (c x) + g (c y)) = x - g (c x) + (y - g (c y)) - (x + y - g (c (x + y))) := by abel
    rwa [e]
  refine ⟨AddMonoidHom.mk' (fun x => mk (c x)) hadd, fun q => ?_, fun x => ?_⟩
  · obtain ⟨w, rfl⟩ := hmk q
    refine ⟨g w, ?_⟩
    show mk (c (g w)) = mk w
    rw [← sub_eq_zero, ← map_sub, ← h2, map_sub]
    have := K.neg_mem (hc (g w))
    rwa [neg_sub] at this
  · show mk (c x) = 0 ↔ x ∈ K
    rw [← h2]
    constructor
    · intro h
      have := K.add_mem (hc x) h
      rwa [sub_add_cancel] at this
    · intro h
      have := K.sub_mem h (hc x)
      rwa [sub_sub_cancel] at this
end GlobalTheory.CompanionTheory.LatCpl
