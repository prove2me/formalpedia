-- Prove2me | Theorems.hex_09.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_exponent_injective_8511e379272a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_exponent_injective_8511e379272a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:40.81394+00:00
-- url     : https://prove2.me/theorems/09796756-1d06-56e4-99bb-f9ef2a557156
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese exponent injective 8511e379272a: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese exponent injective 8511e379272a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese exponent injective 8511e379272a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese exponent injective 8511e379272a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecondVeronese.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecondVeronese.lean#L37-L46

import Mathlib
import Definitions.hex_66.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeronese
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_exponent_injective_8511e379272a (D : ℕ) :
    Function.Injective fun q : Ix (Idx D) =>
      (Finsupp.single q.2.1.1 1 + Finsupp.single q.2.1.2 1 : Fin (D + 1) →₀ ℕ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Veronese».«exponent_injective» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_exponent_injective_8511e379272a
