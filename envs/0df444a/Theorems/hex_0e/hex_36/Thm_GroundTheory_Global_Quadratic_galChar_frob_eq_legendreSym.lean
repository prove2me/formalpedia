-- Prove2me | Theorems.hex_0e.hex_36.Thm_GroundTheory_Global_Quadratic_galChar_frob_eq_legendreSym
-- name    : GroundTheory.Global.Quadratic.galChar_frob_eq_legendreSym
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:33.510279+00:00
-- url     : https://prove2.me/theorems/0e362710-58cf-5bf9-aa91-c2c7b5fa24f7
-- title:
--   Quadratic: gal Char frob eq legendre Sym
-- statement:
--   The Quadratic construction uses the gal Char frob eq legendre Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L182-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L182-L230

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

theorem GroundTheory.Global.Quadratic.galChar_frob_eq_legendreSym (hp : prime v ≠ 2) (h : ¬ (prime v : ℤ) ∣ discr K)
    {φ : Gal(K/ℚ)} (hφ : IsArithFrobAt (𝓞 ℚ) φ w.asIdeal) :
    ((galChar K φ : ℂˣ) : ℂ) = ((legendreSym (prime v) (discr K) : ℤ) : ℂ) := by sorry
