-- Prove2me | Theorems.hex_1b.hex_aa.Thm_GlobalTheory_SgInf_IsomBound_herm_sub_smul
-- name    : GlobalTheory.SgInf.IsomBound.herm_sub_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:52:21.39035+00:00
-- url     : https://prove2.me/theorems/1baa86f9-427e-57c5-92f9-0af213c313fb
-- title:
--   Isom Bound: herm sub smul
-- statement:
--   The Isom Bound construction uses the herm sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L116-L121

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
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem GlobalTheory.SgInf.IsomBound.herm_sub_smul {H : Matrix (Fin n) (Fin n) ℂ} (v w : Fin n → ℂ) (t : ℂ) :
    herm H (v - t • w) (v - t • w) =
      herm H v v - t * herm H w v - star t * herm H v w + star t * t * herm H w w := by sorry
