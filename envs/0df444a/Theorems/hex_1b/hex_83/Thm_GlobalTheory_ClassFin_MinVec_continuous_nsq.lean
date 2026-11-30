-- Prove2me | Theorems.hex_1b.hex_83.Thm_GlobalTheory_ClassFin_MinVec_continuous_nsq
-- name    : GlobalTheory.ClassFin.MinVec.continuous_nsq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:15:53.923623+00:00
-- url     : https://prove2.me/theorems/1b837ecc-9137-5152-af58-dab147ef9c6f
-- title:
--   Min Vec: continuous nsq
-- statement:
--   The Min Vec construction uses the continuous nsq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMinNormTensorOfIsClosedTensorSLOrbit.lean#L39-L41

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

theorem GlobalTheory.ClassFin.MinVec.continuous_nsq {κ : Type} [Fintype κ] : Continuous (nsq : (κ → ℂ) → ℝ) := by sorry
