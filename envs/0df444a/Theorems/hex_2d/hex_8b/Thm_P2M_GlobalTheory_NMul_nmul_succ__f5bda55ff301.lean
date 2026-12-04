-- Prove2me | Theorems.hex_2d.hex_8b.Thm_P2M_GlobalTheory_NMul_nmul_succ__f5bda55ff301
-- name    : P2M_GlobalTheory_NMul_nmul_succ__f5bda55ff301
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:38:41.081418+00:00
-- url     : https://prove2.me/theorems/2d8bb776-3270-4c16-b5e9-bda27f6e184e
-- title:
--   P2 M Global Theory NMul nmul succ  f5bda55ff301: P2 M Global Theory NMul nmul succ  f5bda55ff301
-- statement:
--   The P2 M Global Theory NMul nmul succ  f5bda55ff301 construction uses the P2 M Global Theory NMul nmul succ  f5bda55ff301 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawNatMultipleAddMulLaws.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawNatMultipleAddMulLaws.lean#L18-L21

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_cf.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawPointsCommMonoidSubstHomStatement
import Definitions.hex_ae.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawNatMultipleAddMulLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NMul
variable {R : Type} [CommRing R] {d : ℕ}

theorem P2M_GlobalTheory_NMul_nmul_succ__f5bda55ff301 (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (n : ℕ) :
    nmul μ (n + 1) = op μ (nmul μ n) (fun i => X i) := by sorry

alias «GlobalTheory».«NMul».«nmul_succ'» := P2M_GlobalTheory_NMul_nmul_succ__f5bda55ff301
