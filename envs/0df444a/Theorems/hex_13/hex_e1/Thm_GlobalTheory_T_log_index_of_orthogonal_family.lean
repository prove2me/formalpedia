-- Prove2me | Theorems.hex_13.hex_e1.Thm_GlobalTheory_T_log_index_of_orthogonal_family
-- name    : GlobalTheory.T.log_index_of_orthogonal_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:05.507253+00:00
-- url     : https://prove2.me/theorems/13e1d14f-a19e-5caf-a0a0-6da8aa397dab
-- title:
--   T: log index of orthogonal family
-- statement:
--   The T construction uses the log index of orthogonal family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogIndexOfOrthogonalFamilyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogIndexOfOrthogonalFamilyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_7c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_index_of_orthogonal_family : ∀ (E L Ψ : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Fintype Ψ] (V : Type) [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V) (r : ℕ) (v : Fin r → V), 2 * Fintype.card Ψ = Module.finrank ℚ E → IsOFamily A.ρ A.I v → ∀ s, logIdx (A.tor s) (fun a => eigComp A.ρ (A.σ s) (v a)) / Module.finrank ℚ L = -(r * Real.log (|(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ)))) + Real.log (((oSpan A.ρ v).relIndex A.I : ℕ) : ℝ) / Module.finrank ℚ E := by sorry
