-- Prove2me | Theorems.hex_38.hex_ff.Thm_GlobalTheory_ClassFin_OrbitProper_isCompact_nsq
-- name    : GlobalTheory.ClassFin.OrbitProper.isCompact_nsq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:16:20.102942+00:00
-- url     : https://prove2.me/theorems/38ff1a46-8f7a-4b08-aa9d-d7f42624f5d4
-- title:
--   Orbit Proper: is Compact nsq
-- statement:
--   The Orbit Proper construction uses the is Compact nsq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L123-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L123-L132

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorSLOrbitMapProperOfIsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.OrbitProper
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {m : ℕ} (d : Fin m → ℕ)

theorem GlobalTheory.ClassFin.OrbitProper.isCompact_nsq {κ : Type} [Fintype κ] (C : ℝ) : IsCompact {w : κ → ℂ | nsq w ≤ C} := by sorry
