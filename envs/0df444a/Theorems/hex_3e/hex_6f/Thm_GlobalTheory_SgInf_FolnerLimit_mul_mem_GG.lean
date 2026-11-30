-- Prove2me | Theorems.hex_3e.hex_6f.Thm_GlobalTheory_SgInf_FolnerLimit_mul_mem_GG
-- name    : GlobalTheory.SgInf.FolnerLimit.mul_mem_GG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:41:27.597167+00:00
-- url     : https://prove2.me/theorems/3e6f9781-b40d-5f1e-ba47-748253f356cb
-- title:
--   Folner Limit: mul mem GG
-- statement:
--   The Folner Limit construction uses the mul mem GG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFolnerOverlapAverageTendstoForm.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFolnerOverlapAverageTendstoForm.lean#L10-L16

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_c1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FolnerSingleTranslateProportionTendstoOneStatement
import Definitions.hex_02.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFolnerOverlapAverageTendstoForm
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
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FolnerLimit

theorem GlobalTheory.SgInf.FolnerLimit.mul_mem_GG {k r : ℕ} {g g' : Mat k r} (hg : g ∈ GG k r) (hg' : g' ∈ GG k r) : g * g' ∈ GG k r := by sorry
