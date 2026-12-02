-- Prove2me | Theorems.hex_13.hex_7e.Thm_UmegakiDPI_tendsto_lam_log_lam_mul
-- name    : UmegakiDPI.tendsto_lam_log_lam_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:50:56.615417+00:00
-- url     : https://prove2.me/theorems/137e2fe2-cd95-5873-a97d-51ec4956289f
-- title:
--   Umegaki DPI: tendsto lam log lam mul
-- statement:
--   The Umegaki DPI construction uses the tendsto lam log lam mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L318-L329
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L318-L329

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem UmegakiDPI.tendsto_lam_log_lam_mul {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun lam : ℝ => lam * Real.log (lam * c)) (𝓝[>] (0:ℝ)) (𝓝 0) := by sorry
