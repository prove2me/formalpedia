-- Prove2me | Theorems.hex_0d.hex_72.Thm_GlobalTheory_SgInf_continuousOn_isomConst
-- name    : GlobalTheory.SgInf.continuousOn_isomConst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:36.301798+00:00
-- url     : https://prove2.me/theorems/0d72bf3e-ac7b-5ceb-941f-5a095c5ed2cc
-- title:
--   Sg Inf: continuous On isom Const
-- statement:
--   The Sg Inf construction uses the continuous On isom Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L323-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L323-L338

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

theorem GlobalTheory.SgInf.continuousOn_isomConst (z z' : Fin (2 * r + k + 1) → ℂ) (C : Set (Mat k r))
    (hC : ∀ γ ∈ C, IsUnit (gramM k r z z' γ).det) : ContinuousOn (isomConst z z') C := by sorry
