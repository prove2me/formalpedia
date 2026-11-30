-- Prove2me | Theorems.hex_17.hex_a6.Thm_GlobalTheory_SgInf_LocEmb_det_ne_zero_of_mem
-- name    : GlobalTheory.SgInf.LocEmb.det_ne_zero_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:54:16.433341+00:00
-- url     : https://prove2.me/theorems/17a6c5ab-87b8-59d0-95ae-8386fc9cc42b
-- title:
--   Loc Emb: det ne zero of mem
-- statement:
--   The Loc Emb construction uses the det ne zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralCompactLeQuotientMeasureBessel.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralCompactLeQuotientMeasureBessel.lean#L15-L24

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_0d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralCompactLeQuotientMeasureBessel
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
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.LocEmb
variable {k r : ℕ}

theorem GlobalTheory.SgInf.LocEmb.det_ne_zero_of_mem {g : Mat k r} (hg : g ∈ GG k r) : g.det ≠ 0 := by sorry
