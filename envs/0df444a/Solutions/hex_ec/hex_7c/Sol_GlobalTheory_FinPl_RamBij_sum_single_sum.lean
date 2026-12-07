-- Prove2me | solution 1 for GlobalTheory.FinPl.RamBij.sum_single_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:18:59.569147+00:00
-- url     : https://prove2.me/submissions/a574a134-4098-4ee8-88de-cea72bf08b13

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_df.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairOperatorStatement
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorBijectiveFiniteTranslationCombin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl GlobalTheory.IndefiniteRowSideFullHecke.AdjointOperatorIdentities
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.RamBij
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p : SplitPt D k} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.FinPl.RamBij
theorem _root_.solution (β : Frame p S n) {ι : Type} (s : Finset ι) (g : ι → GL n k) (a : ι → ℂ)
    (φ₀ : GA D S → ℂ) :
    (∑ i ∈ s, Finsupp.single (g i) (a i)).sum (fun h b => b • β.rep h φ₀) = ∑ i ∈ s, a i • β.rep (g i) φ₀ := by
  rw [← Finsupp.sum_finset_sum_index (fun h => zero_smul ℂ (β.rep h φ₀)) (fun h _ _ => add_smul _ _ (β.rep h φ₀))]
  exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (zero_smul ℂ _)
end GlobalTheory.FinPl.RamBij
