-- Prove2me | Theorems.hex_45.hex_9d.Thm_GlobalTheory_FockDeg_plusPart_add
-- name    : GlobalTheory.FockDeg.plusPart_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:23:01.014135+00:00
-- url     : https://prove2.me/theorems/459d65d5-97b7-505c-937c-93be4c398a20
-- title:
--   Fock Deg: plus Part add
-- statement:
--   The Fock Deg construction uses the plus Part add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L19-L37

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
variable {σ : Type}

theorem GlobalTheory.FockDeg.plusPart_add (U D : Module.End ℂ (MvPolynomial σ ℂ))
    (hU : ∀ d P, P ∈ homog σ d → U P ∈ homog σ (d + 2))
    (hD : ∀ d P, P ∈ homog σ d → D P ∈ homog σ (d - 2)) (P : MvPolynomial σ ℂ) :
    plusPart (U + D) P = U P := by sorry
