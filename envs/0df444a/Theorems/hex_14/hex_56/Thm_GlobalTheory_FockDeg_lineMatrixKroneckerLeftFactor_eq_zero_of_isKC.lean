-- Prove2me | Theorems.hex_14.hex_56.Thm_GlobalTheory_FockDeg_lineMatrixKroneckerLeftFactor_eq_zero_of_isKC
-- name    : GlobalTheory.FockDeg.lineMatrixKroneckerLeftFactor_eq_zero_of_isKC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:36:27.951138+00:00
-- url     : https://prove2.me/theorems/1456b933-df32-573c-b4bb-83e0c7dab16f
-- title:
--   Fock Deg: line Matrix Kronecker Left Factor eq zero of is KC
-- statement:
--   The Fock Deg construction uses the line Matrix Kronecker Left Factor eq zero of is KC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L309-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L309-L315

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

theorem GlobalTheory.FockDeg.lineMatrixKroneckerLeftFactor_eq_zero_of_isKC {Z : Mat p q} (hZ : IsKC Z) (l l' : Ln p q r s) (h : linePos l ≠ linePos l') :
    kr1 r s Z l l' = 0 := by sorry
