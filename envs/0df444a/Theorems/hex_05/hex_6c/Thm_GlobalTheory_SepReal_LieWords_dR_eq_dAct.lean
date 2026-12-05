-- Prove2me | Theorems.hex_05.hex_6c.Thm_GlobalTheory_SepReal_LieWords_dR_eq_dAct
-- name    : GlobalTheory.SepReal.LieWords.dR_eq_dAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:53:27.477555+00:00
-- url     : https://prove2.me/theorems/056ce0b9-aea2-5c1e-a4fd-2fadde9ea026
-- title:
--   Lie Words: d R eq d Act
-- statement:
--   The Lie Words construction uses the d R eq d Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeLieWordNormBound.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeLieWordNormBound.lean#L15-L19

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_1f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOfMemLowKSub
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeMultiplicityOneLargeGaps
import Definitions.hex_65.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeInfinitesimalCharLargeGap
import Definitions.hex_e8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsLieIff
import Definitions.hex_8e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeLieWordNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.LieWords

theorem GlobalTheory.SepReal.LieWords.dR_eq_dAct {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : Mat m → (H →L[ℂ] H)) : dR π = GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace.dAct π := by sorry
