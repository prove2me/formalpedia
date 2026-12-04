-- Prove2me | Theorems.hex_38.hex_19.Thm_GlobalTheory_UnitaryPolar_jm_conjTranspose
-- name    : GlobalTheory.UnitaryPolar.jm_conjTranspose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:03:01.176769+00:00
-- url     : https://prove2.me/theorems/3819e2da-7207-5b97-8f08-723d8c344b6d
-- title:
--   Unitary Polar: jm conj Transpose
-- statement:
--   The Unitary Polar construction uses the jm conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarDecompositionIndefiniteUnitary.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarDecompositionIndefiniteUnitary.lean#L75-L76

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_5d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarDecompositionIndefiniteUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.UnitaryPolar
open Matrix
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.UnitaryPolar.jm_conjTranspose (R S : ℕ) : (Jm R S)ᴴ = Jm R S := by sorry
