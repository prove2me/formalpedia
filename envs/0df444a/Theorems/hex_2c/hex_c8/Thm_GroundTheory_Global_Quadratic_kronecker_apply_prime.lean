-- Prove2me | Theorems.hex_2c.hex_c8.Thm_GroundTheory_Global_Quadratic_kronecker_apply_prime
-- name    : GroundTheory.Global.Quadratic.kronecker_apply_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:16.053546+00:00
-- url     : https://prove2.me/theorems/2cc8b588-a55d-547e-85b6-e6334a311543
-- title:
--   Quadratic: kronecker apply prime
-- statement:
--   The Quadratic construction uses the kronecker apply prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L246-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L246-L259

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem GroundTheory.Global.Quadratic.kronecker_apply_prime (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    kronecker K p = (legendreSym p (discr K) : ℂ) := by sorry
