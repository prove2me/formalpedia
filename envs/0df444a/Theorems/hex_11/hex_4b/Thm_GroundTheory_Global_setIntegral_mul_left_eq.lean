-- Prove2me | Theorems.hex_11.hex_4b.Thm_GroundTheory_Global_setIntegral_mul_left_eq
-- name    : GroundTheory.Global.setIntegral_mul_left_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:47:29.040186+00:00
-- url     : https://prove2.me/theorems/114b7d90-e815-5a8e-b5ab-d9876a54e27e
-- title:
--   Global: set Integral mul left eq
-- statement:
--   The Global construction uses the set Integral mul left eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L119-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L119-L131

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.setIntegral_mul_left_eq {h : normOneSubgroup K → ℂ}
    (hh : ∀ (ξ : Kˣ) (u : normOneSubgroup K), h (u * diagonalToNormOne K ξ) = h u)
    (v : normOneSubgroup K) :
    ∫ u in normOneFundamentalDomain K, h (v * u) ∂normOneMeasure K =
      ∫ u in normOneFundamentalDomain K, h u ∂normOneMeasure K := by sorry
