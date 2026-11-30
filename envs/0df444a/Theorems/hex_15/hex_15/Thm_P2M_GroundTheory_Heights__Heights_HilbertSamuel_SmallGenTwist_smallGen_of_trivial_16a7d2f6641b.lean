-- Prove2me | Theorems.hex_15.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_of_trivial_16a7d2f6641b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_of_trivial_16a7d2f6641b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:28:32.529003+00:00
-- url     : https://prove2.me/theorems/15150be1-e211-5fdd-8bc1-dd4027edabe3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen of trivial 16a7d2f6641b: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen of trivial 16a7d2f664
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen of trivial 16a7d2f6641b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen of trivial 16a7d2f6641b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L149-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L149-L167

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenTwist
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_of_trivial_16a7d2f6641b (y : (Σ k, ι k) → Ω) (E : HermLine ι) (hEa : E.a = 0) (hEh : ∀ z, E.h z = 1) :
    SmallGen y E := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenTwist».«smallGen_of_trivial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_of_trivial_16a7d2f6641b
