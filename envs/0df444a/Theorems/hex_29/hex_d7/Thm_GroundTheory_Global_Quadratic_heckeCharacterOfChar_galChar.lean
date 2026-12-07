-- Prove2me | Theorems.hex_29.hex_d7.Thm_GroundTheory_Global_Quadratic_heckeCharacterOfChar_galChar
-- name    : GroundTheory.Global.Quadratic.heckeCharacterOfChar_galChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:32.441427+00:00
-- url     : https://prove2.me/theorems/29d7e574-d2ca-5548-94ac-9bf9c8926f9c
-- title:
--   Quadratic: hecke Character Of Char gal Char
-- statement:
--   The Quadratic construction uses the hecke Character Of Char gal Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L153-L155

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

theorem GroundTheory.Global.Quadratic.heckeCharacterOfChar_galChar :
    heckeCharacterOfChar (galChar K) = DirichletHecke.heckeCharacter (kronecker K) := by sorry
