-- Prove2me | Theorems.hex_30.hex_94.Thm_GlobalTheory_SgInf_OpNormU_opn_Hpk
-- name    : GlobalTheory.SgInf.OpNormU.opn_Hpk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:53:50.049131+00:00
-- url     : https://prove2.me/theorems/3094494b-ad24-4066-8310-10edfae1619b
-- title:
--   Op Norm U: opn Hpk
-- statement:
--   The Op Norm U construction uses the opn Hpk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelUnitaryGroupOpNormProperties.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelUnitaryGroupOpNormProperties.lean#L83-L90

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

theorem GlobalTheory.SgInf.OpNormU.opn_Hpk (k r : ℕ) : opn (Hpk k r) = 1 := by sorry
