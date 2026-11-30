-- Prove2me | solution 1 for GlobalTheory.T.hermFramePair_exists_unipotent_split_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:57:38.028731+00:00
-- url     : https://prove2.me/submissions/91bde1ae-57ce-4bc4-ba25-8c563e022f84

import Mathlib
import Definitions.hex_71.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairExistsUnipotentSplitLattice
import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_95.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairExistsUnipotentSplitLatticeStatement
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_DegCnt_SplitLift_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → ∃ s ∈ N.R, N.Split (s • Λ) := by
  first | exact @GlobalTheory.DegCnt.SplitLift.main | exact GlobalTheory.DegCnt.SplitLift.main | (intros; apply GlobalTheory.DegCnt.SplitLift.main <;> assumption)
end _root_.GlobalTheory.T
