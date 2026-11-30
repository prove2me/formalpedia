-- Prove2me | Theorems.hex_40.hex_cd.Thm_GlobalTheory_T_host_imagQuadratic_isGalois_units_pm_one
-- name    : GlobalTheory.T.host_imagQuadratic_isGalois_units_pm_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:20.822548+00:00
-- url     : https://prove2.me/theorems/40cd5fe4-78b2-5a19-a2d1-fcaf88b7690c
-- title:
--   T: host imag Quadratic is Galois units pm one
-- statement:
--   The T construction uses the host imag Quadratic is Galois units pm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HostImagQuadraticIsGaloisUnitsPmOneStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HostImagQuadraticIsGaloisUnitsPmOneStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostImagQuadraticIsGaloisUnitsPmOne
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostImagQuadraticIsGaloisUnitsPmOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.host_imagQuadratic_isGalois_units_pm_one : ∀ D : Formalism.BasicNotions.D7, IsGalois ℚ D.host.K ∧ ∀ u : (𝓞 D.host.K)ˣ, u = 1 ∨ u = -1 := by sorry
