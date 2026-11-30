-- Prove2me | Theorems.hex_39.hex_73.Thm_GlobalTheory_ClassFin_OrbitProper_mul_adj
-- name    : GlobalTheory.ClassFin.OrbitProper.mul_adj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:14:49.605364+00:00
-- url     : https://prove2.me/theorems/39737027-8fae-402c-afc6-5b61d22e8158
-- title:
--   Orbit Proper: mul adj
-- statement:
--   The Orbit Proper construction uses the mul adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L81-L82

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

theorem GlobalTheory.ClassFin.OrbitProper.mul_adj {y : Matrix ι ι ℂ} (hy : y.det = 1) : y * y.adjugate = 1 := by sorry
