-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinTestTw.tsupport_indicator_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:58:15.400353+00:00
-- url     : https://prove2.me/submissions/ddcc36e0-28d8-470d-bf4e-763197f7fba9

import Mathlib
import Definitions.hex_88.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FinConv
import Definitions.hex_10.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLevelFacts
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Definitions.hex_91.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartRestrictedProductIffForall
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocGLMemKglob
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Theorems.hex_08.hex_10.Thm_GlobalTheory_CompanionTheory_FinTestTw_isRestrW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinTestTw
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.FC GlobalTheory.CompanionTheory.FinLevelTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace GlobalTheory.CompanionTheory.FinTestTw
theorem _root_.solution (w : Pl E) :
    tsupport ((K2 a b w : Set (GLw a w × GLw b w)).indicator (1 : GLw a w × GLw b w → ℂ)) ⊆
      (K2 a b w : Set (GLw a w × GLw b w)) :=
  closure_minimal (fun _ hx => by_contra fun h => hx (Set.indicator_of_notMem h _)) ((isRestrW a b).isCompact_K w).isClosed
end GlobalTheory.CompanionTheory.FinTestTw
