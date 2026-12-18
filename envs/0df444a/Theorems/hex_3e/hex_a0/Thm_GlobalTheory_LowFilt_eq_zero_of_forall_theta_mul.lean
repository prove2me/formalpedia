-- Prove2me | Theorems.hex_3e.hex_a0.Thm_GlobalTheory_LowFilt_eq_zero_of_forall_theta_mul
-- name    : GlobalTheory.LowFilt.eq_zero_of_forall_theta_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:09:07.213736+00:00
-- url     : https://prove2.me/theorems/3ea046e8-10f3-585c-8200-17ae7d603cea
-- title:
--   Low Filt: eq zero of forall theta mul
-- statement:
--   The Low Filt construction uses the eq zero of forall theta mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearFormFactorThroughTraceGenerator.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearFormFactorThroughTraceGenerator.lean#L19-L27

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_09.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFormFactorThroughTraceGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt

theorem GlobalTheory.LowFilt.eq_zero_of_forall_theta_mul {E : Type} [Field E] [NumberField E] {θ : 𝓞 E →+ ℤ} (hθ : θ ≠ 0)
    {t : 𝓞 E} (h : ∀ u, θ (t * u) = 0) : t = 0 := by sorry
