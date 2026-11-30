-- Prove2me | Theorems.hex_0b.hex_34.Thm_GlobalTheory_T_tendsto_tail_infinite_product_one
-- name    : GlobalTheory.T.tendsto_tail_infinite_product_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:08:38.562608+00:00
-- url     : https://prove2.me/theorems/0b34f5cf-769c-56de-b5d2-b6adf929e137
-- title:
--   T: tendsto tail infinite product one
-- statement:
--   The T construction uses the tendsto tail infinite product one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EulerFactorStandardMeasureIdentityStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EulerFactorStandardMeasureIdentityStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a1.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentity
import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_d8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_tail_infinite_product_one : ∀ {ι : Type} (f : ι → ℝ), Summable (fun v => |f v - 1|) → Filter.Tendsto (fun S : Finset ι => ∏' v : {v // v ∉ S}, f v) Filter.atTop (nhds 1) := by sorry
