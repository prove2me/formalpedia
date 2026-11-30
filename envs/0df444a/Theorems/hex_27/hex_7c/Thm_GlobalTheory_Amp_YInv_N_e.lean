-- Prove2me | Theorems.hex_27.hex_7c.Thm_GlobalTheory_Amp_YInv_N_e
-- name    : GlobalTheory.Amp.YInv.N_e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:07:31.108046+00:00
-- url     : https://prove2.me/theorems/277c6ce3-3e97-438d-a95a-80b6d5d409ed
-- title:
--   YInv: N e
-- statement:
--   The YInv construction uses the N e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L116-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L116-L129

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

theorem GlobalTheory.Amp.YInv.N_e {n : Mat k r} (hn : n ∈ Nset k r) (a : Fin r) :
    n *ᵥ bvec (eI k r a) = ∑ b : Fin r, n (eI k r b) (eI k r a) • bvec (eI k r b) := by sorry
