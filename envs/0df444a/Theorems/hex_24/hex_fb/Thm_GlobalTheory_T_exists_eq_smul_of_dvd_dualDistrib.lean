-- Prove2me | Theorems.hex_24.hex_fb.Thm_GlobalTheory_T_exists_eq_smul_of_dvd_dualDistrib
-- name    : GlobalTheory.T.exists_eq_smul_of_dvd_dualDistrib
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:40:08.440652+00:00
-- url     : https://prove2.me/theorems/24fb1a23-217a-510c-be46-82e44a558cd7
-- title:
--   T: exists eq smul of dvd dual Distrib
-- statement:
--   The T construction uses the exists eq smul of dvd dual Distrib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorProjectiveDvdOfCoordDvdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorProjectiveDvdOfCoordDvdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProjectiveDvdOfCoordDvd
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_58.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProjectiveDvdOfCoordDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_eq_smul_of_dvd_dualDistrib : ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (N : Type) [AddCommGroup N] [Module O N] [Module.Projective O M] [Module.Projective O N] (a : O) (z : M ⊗[O] N), (∀ (φ : Module.Dual O M) (ψ : Module.Dual O N), a ∣ TensorProduct.dualDistrib O M N (φ ⊗ₜ ψ) z) → ∃ y, z = a • y := by sorry
