-- Prove2me | Theorems.hex_3f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_rescale_mul_div_pow_e6af00ffb7da
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_rescale_mul_div_pow_e6af00ffb7da
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:25.605862+00:00
-- url     : https://prove2.me/theorems/3fd291b8-4482-51ce-ab76-7187177a7ff4
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly rescale mul div pow e6af00ffb7da: P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly rescale mul div pow e6af00ffb7da
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly rescale mul div pow e6af00ffb7da construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly rescale mul div pow e6af00ffb7da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L76-L79

import Mathlib
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_43.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNVbInt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_64.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology PtsPencil
open GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_rescale_mul_div_pow_e6af00ffb7da (x c s : ℝ) (n i : ℕ) (hx : x ≠ 0) (hi : i ≤ n) :
    c * 1 ^ i * x ^ (n - i) * s / x ^ n = c * s * (1 / x) ^ i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OmNPoly».«rescale_mul_div_pow» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_rescale_mul_div_pow_e6af00ffb7da
