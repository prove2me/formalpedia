-- Prove2me | Theorems.hex_03.hex_7c.Thm_GroundTheory_Global_Quadratic_eq_one_of_mem_inertia
-- name    : GroundTheory.Global.Quadratic.eq_one_of_mem_inertia
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:32.16564+00:00
-- url     : https://prove2.me/theorems/037c93bc-56f2-5543-92ca-51f417cb05c8
-- title:
--   Quadratic: eq one of mem inertia
-- statement:
--   The Quadratic construction uses the eq one of mem inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L132-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L132-L146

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

theorem GroundTheory.Global.Quadratic.eq_one_of_mem_inertia (hp : prime v ≠ 2) (h : ¬ (prime v : ℤ) ∣ discr K) {σ : Gal(K/ℚ)}
    (hσ : σ ∈ w.asIdeal.inertia Gal(K/ℚ)) : σ = 1 := by sorry
