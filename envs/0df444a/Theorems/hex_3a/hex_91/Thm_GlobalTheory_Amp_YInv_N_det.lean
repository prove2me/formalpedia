-- Prove2me | Theorems.hex_3a.hex_91.Thm_GlobalTheory_Amp_YInv_N_det
-- name    : GlobalTheory.Amp.YInv.N_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:23:26.002922+00:00
-- url     : https://prove2.me/theorems/3a91c2e3-056a-5048-971d-8eefe6b88d7f
-- title:
--   YInv: N det
-- statement:
--   The YInv construction uses the N det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L131-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L131-L149

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YInv
variable {k r : ℕ}

theorem GlobalTheory.Amp.YInv.N_det {n : Mat k r} (hn : n ∈ Nset k r) :
    (Matrix.of fun b a : Fin r => n (eI k r b) (eI k r a)).det = 1 := by sorry
