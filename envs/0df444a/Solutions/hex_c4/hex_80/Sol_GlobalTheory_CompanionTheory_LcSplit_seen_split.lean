-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LcSplit.seen_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:02:44.185034+00:00
-- url     : https://prove2.me/submissions/326ba70d-4522-4bee-a073-979026f713cd

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_47.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGoodReduction
import Definitions.hex_53.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairLocalAuxiliaryStatement
import Definitions.hex_73.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairInvolutionContinuous
import Definitions.hex_ac.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceLocalElement
import Definitions.hex_63.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedOrbitalPairConvolutionStatement
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PLocPrjGOfNotMem
import Definitions.hex_f0.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.LcSplit
theorem _root_.solution (φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ) (w : Pl E) (hs : IsSplitAt w) :
    seen φ₁ φ₂ w = fun y => hint (K2 a b w) fun z => φ₁ w z * φ₂ w (z⁻¹ * y) := by
  funext y
  unfold seen
  rw [if_pos hs]
end GlobalTheory.CompanionTheory.LcSplit
