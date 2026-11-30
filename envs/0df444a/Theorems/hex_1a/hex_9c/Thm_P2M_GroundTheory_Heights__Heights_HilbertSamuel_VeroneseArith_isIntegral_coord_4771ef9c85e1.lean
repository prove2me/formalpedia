-- Prove2me | Theorems.hex_1a.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_isIntegral_coord_4771ef9c85e1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_isIntegral_coord_4771ef9c85e1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:30:08.23502+00:00
-- url     : https://prove2.me/theorems/1a9c781e-7826-5da2-bf22-22d3187b56af
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Arith is Integral coord 4771ef9c85e1: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Arith is Integral coord 4771ef9c85e1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Arith is Integral coord 4771ef9c85e1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Arith is Integral coord 4771ef9c85e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseArith.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseArith.lean#L51-L62

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_9d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
open Veronese

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_isIntegral_coord_4771ef9c85e1 (D : ℕ) (q : Ix (Idx D)) :
    IsIntegral (coneRing ℤ (x D ∘ sq D)) (Polynomial.C (x D q) * Polynomial.X : Polynomial (Fld D)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseArith».«isIntegral_coord» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_isIntegral_coord_4771ef9c85e1
