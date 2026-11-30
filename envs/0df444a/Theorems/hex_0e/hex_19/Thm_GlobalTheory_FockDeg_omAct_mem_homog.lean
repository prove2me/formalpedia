-- Prove2me | Theorems.hex_0e.hex_19.Thm_GlobalTheory_FockDeg_omAct_mem_homog
-- name    : GlobalTheory.FockDeg.omAct_mem_homog
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:36:27.954557+00:00
-- url     : https://prove2.me/theorems/0e19ff97-685d-579f-b788-3e0f2aab81aa
-- title:
--   Fock Deg: om Act mem homog
-- statement:
--   The Fock Deg construction uses the om Act mem homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L164-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L164-L173

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
variable {p q r s : ℕ}

theorem GlobalTheory.FockDeg.omAct_mem_homog {M : Matrix (Ln p q r s) (Ln p q r s) ℂ}
    (hM : ∀ l l', linePos l ≠ linePos l' → M l l' = 0) {d : ℕ} {P : Pol p q r s}
    (hP : P ∈ homog (Ix p q × Ix r s) d) : omAct p q r s M P ∈ homog (Ix p q × Ix r s) d := by sorry
