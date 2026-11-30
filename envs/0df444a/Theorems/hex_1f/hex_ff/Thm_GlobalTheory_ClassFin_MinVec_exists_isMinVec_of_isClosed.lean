-- Prove2me | Theorems.hex_1f.hex_ff.Thm_GlobalTheory_ClassFin_MinVec_exists_isMinVec_of_isClosed
-- name    : GlobalTheory.ClassFin.MinVec.exists_isMinVec_of_isClosed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:21:50.866839+00:00
-- url     : https://prove2.me/theorems/1fffe5e4-54e7-4b37-b00b-8359eb199ef5
-- title:
--   Min Vec: exists is Min Vec of is Closed
-- statement:
--   The Min Vec construction uses the exists is Min Vec of is Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L43-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L43-L62

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_94.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsMinNormTensorOfIsClosedTensorSLOrbit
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
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.MinVec

theorem GlobalTheory.ClassFin.MinVec.exists_isMinVec_of_isClosed (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ)
    (v : TIdx ι d → ℂ) (hc : IsClosed (orb d v)) : ∃ w ∈ orb d v, IsMinVec d w := by sorry
