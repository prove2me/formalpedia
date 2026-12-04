-- Prove2me | Theorems.hex_40.hex_a8.Thm_GlobalTheory_Proof_IntegralEigenCombination_eigGen_integral_comb
-- name    : GlobalTheory.Proof.IntegralEigenCombination.eigGen_integral_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:08.821839+00:00
-- url     : https://prove2.me/theorems/40a81067-a841-504d-a58d-9db1663fa6e9
-- title:
--   Integral Eigen Combination: eig Gen integral comb
-- statement:
--   The Integral Eigen Combination construction uses the eig Gen integral comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralEigenCombination.lean#L11-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralEigenCombination.lean#L11-L40

import Mathlib
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralEigenCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.IntegralEigenCombination

theorem GlobalTheory.Proof.IntegralEigenCombination.eigGen_integral_comb : ∀ (D : D7) (cD : D.what₂.Tau → ℂ), Formalism.L2.Ker.IsDgen D cD → ∀ (p : ℕ) [Fact p.Prime] (lm : TaylorLogMetric.Qbar →+* ℂ_[p]), ∀ τ : D.what₂.Tau, ∃ (n : ℕ) (r : Fin n → ℂ_[p]) (a : Fin n → D.host.E), (∀ j, ‖r j‖ ≤ 1) ∧ (∀ j, a j ∈ D.host.AA0) ∧ ∀ τ', ∑ j, r j * tauEmb D lm τ' (a j) = if τ' = τ then lamC lm (cD τ) else 0 := by sorry
