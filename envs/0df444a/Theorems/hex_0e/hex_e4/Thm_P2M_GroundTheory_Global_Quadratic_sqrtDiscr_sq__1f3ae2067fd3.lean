-- Prove2me | Theorems.hex_0e.hex_e4.Thm_P2M_GroundTheory_Global_Quadratic_sqrtDiscr_sq__1f3ae2067fd3
-- name    : P2M_GroundTheory_Global_Quadratic_sqrtDiscr_sq__1f3ae2067fd3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:33.103012+00:00
-- url     : https://prove2.me/theorems/0ee41bff-9219-5e3f-a919-1ecbc70f4d3e
-- title:
--   P2 M Ground Theory Global Quadratic sqrt Discr sq  1f3ae2067fd3: P2 M Ground Theory Global Quadratic sqrt Discr sq  1f3ae2067fd3
-- statement:
--   The P2 M Ground Theory Global Quadratic sqrt Discr sq  1f3ae2067fd3 construction uses the P2 M Ground Theory Global Quadratic sqrt Discr sq  1f3ae2067fd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L119-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L119-L120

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
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]

theorem P2M_GroundTheory_Global_Quadratic_sqrtDiscr_sq__1f3ae2067fd3 : sqrtDiscr K ^ 2 = (discr K : 𝓞 K) := by sorry

alias «GroundTheory».«Global».«Quadratic».«sqrtDiscr_sq'» := P2M_GroundTheory_Global_Quadratic_sqrtDiscr_sq__1f3ae2067fd3
