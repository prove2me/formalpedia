-- Prove2me | Theorems.hex_09.hex_91.Thm_GlobalTheory_SgInf_OpNormU_left_inv
-- name    : GlobalTheory.SgInf.OpNormU.left_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:24:58.425372+00:00
-- url     : https://prove2.me/theorems/0991bce8-bd93-4664-a17b-bcee1d696820
-- title:
--   Op Norm U: left inv
-- statement:
--   The Op Norm U construction uses the left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelUnitaryGroupOpNormProperties.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelUnitaryGroupOpNormProperties.lean#L92-L95

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormProperties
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
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.OpNormU
variable {k r : ℕ}

theorem GlobalTheory.SgInf.OpNormU.left_inv {g : Mat k r} (hg : g ∈ GG k r) : Hpk k r * gᴴ * Hpk k r * g = 1 := by sorry
