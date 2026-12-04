-- Prove2me | Theorems.hex_0a.hex_91.Thm_GlobalTheory_LogDR_StabTheta_theta_dlog
-- name    : GlobalTheory.LogDR.StabTheta.theta_dlog
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:37.493756+00:00
-- url     : https://prove2.me/theorems/0a91d44b-0f24-512f-b35e-aac7b17ba2d2
-- title:
--   Stab Theta: theta dlog
-- statement:
--   The Stab Theta construction uses the theta dlog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerContractionChartForms.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerContractionChartForms.lean#L42-L46

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_55.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerContractionChartForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.StabTheta
variable {K : Type} [Field K]

theorem GlobalTheory.LogDR.StabTheta.theta_dlog {n : ℕ} (x : Fin n → Kˣ) (i : Fin n) (θ : abelian₂ K →ₗ[K] abelian₂ K)
    (hθ : IsEulerContraction x i θ) (j : Fin n) :
    θ (ExteriorAlgebra.ι K (dlog (x j))) = algebraMap K (abelian₂ K) (if j = i then 1 else 0) := by sorry
