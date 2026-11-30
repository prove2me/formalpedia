-- Prove2me | Theorems.hex_16.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_horiz_eq_fb0c4bdc52aa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_horiz_eq_fb0c4bdc52aa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:27:39.670246+00:00
-- url     : https://prove2.me/theorems/16092106-5d75-5dc3-b6b9-90b17b51b290
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle horiz eq fb0c4bdc52aa: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle horiz eq fb0c4bdc52aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle horiz eq fb0c4bdc52aa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle horiz eq fb0c4bdc52aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCoeffCycle.lean#L173-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCoeffCycle.lean#L173-L191

import Mathlib
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
import Definitions.hex_0e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockHorizDiv
import Definitions.hex_d9.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockTop
import Definitions.hex_e1.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricTransportSmooth
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCoeffCycle
variable {κ : Type} [Fintype κ]
variable {Ω : Type} [Field Ω] [CharZero Ω]
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_horiz_eq_fb0c4bdc52aa (hH : TwoBlockHorizDiv.Statement) {x : Ix κ → Ω} {B : Matrix (Ix κ) (Ix κ) ℚ} {c : κ}
    {l : Ix κ → ℤ} (hsp : Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range (matAct B x)))
    (hl : x ⟨(), c⟩ = ∑ j, (l j : Ω) * matAct B x j) (f : Ideal (MRing (FinTwoTypeFamily κ)) → ℝ) :
    ∑ᶠ W ∈ divSupp (twoBlockIdeal x (matAct B x)) (twoBlockNum l),
        (multAt (twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockNum l}) W : ℝ) *
          (if IsHorizontal W then f W else 0) =
      ∑ᶠ W ∈ divSupp (twoBlockIdeal x (matAct B x)) (twoBlockDen c),
        (multAt (twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockDen c}) W : ℝ) *
          (if IsHorizontal W then f W else 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockCoeffCycle».«horiz_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_horiz_eq_fb0c4bdc52aa
