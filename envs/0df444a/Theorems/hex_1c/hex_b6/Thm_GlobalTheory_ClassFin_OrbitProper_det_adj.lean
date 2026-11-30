-- Prove2me | Theorems.hex_1c.hex_b6.Thm_GlobalTheory_ClassFin_OrbitProper_det_adj
-- name    : GlobalTheory.ClassFin.OrbitProper.det_adj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:14:43.700359+00:00
-- url     : https://prove2.me/theorems/1cb67264-c70f-40d4-9f1d-d8cff4829788
-- title:
--   Orbit Proper: det adj
-- statement:
--   The Orbit Proper construction uses the det adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L75-L76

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

theorem GlobalTheory.ClassFin.OrbitProper.det_adj {y : Matrix ι ι ℂ} (hy : y.det = 1) : y.adjugate.det = 1 := by sorry
