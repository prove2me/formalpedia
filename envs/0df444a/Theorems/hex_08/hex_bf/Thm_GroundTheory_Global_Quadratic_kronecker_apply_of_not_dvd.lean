-- Prove2me | Theorems.hex_08.hex_bf.Thm_GroundTheory_Global_Quadratic_kronecker_apply_of_not_dvd
-- name    : GroundTheory.Global.Quadratic.kronecker_apply_of_not_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:25.057411+00:00
-- url     : https://prove2.me/theorems/08bf2546-252a-512f-85e9-984e15443673
-- title:
--   Quadratic: kronecker apply of not dvd
-- statement:
--   The Quadratic construction uses the kronecker apply of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L232-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L232-L242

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

theorem GroundTheory.Global.Quadratic.kronecker_apply_of_not_dvd (hp : prime v ≠ 2) (h : ¬ (prime v : ℤ) ∣ discr K) :
    kronecker K (prime v) = ((legendreSym (prime v) (discr K) : ℤ) : ℂ) := by sorry
