-- Prove2me | Theorems.hex_32.hex_f9.Thm_GlobalTheory_SgInf_continuous_gramVec
-- name    : GlobalTheory.SgInf.continuous_gramVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:23:19.435186+00:00
-- url     : https://prove2.me/theorems/32f9a01a-ecf0-4c52-8505-12c43171f448
-- title:
--   Sg Inf: continuous gram Vec
-- statement:
--   The Sg Inf construction uses the continuous gram Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L305-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L305-L309

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf
open IsomBound FrameBound
variable {k r : ℕ}

theorem GlobalTheory.SgInf.continuous_gramVec (z z' : Fin (2 * r + k + 1) → ℂ) (i : Fin (r + 1) ⊕ Fin (r + 1)) :
    Continuous fun γ : Mat k r => gramVec k r z z' γ i := by sorry
