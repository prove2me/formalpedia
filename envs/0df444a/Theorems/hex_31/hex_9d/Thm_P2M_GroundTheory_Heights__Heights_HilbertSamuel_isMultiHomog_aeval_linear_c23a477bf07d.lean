-- Prove2me | Theorems.hex_31.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_aeval_linear_c23a477bf07d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_aeval_linear_c23a477bf07d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:28:17.226347+00:00
-- url     : https://prove2.me/theorems/319d7274-b849-5966-9bcb-8e75c72a82f8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog aeval linear c23a477bf07d: P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog aeval linear c23a477bf07d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog aeval linear c23a477bf07d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog aeval linear c23a477bf07d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsLinearIndependentOfGenerates.lean#L25-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsLinearIndependentOfGenerates.lean#L25-L49

import Mathlib
import Definitions.hex_cc.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefFibresAmple
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_aeval_linear_c23a477bf07d {κ κ' : Type} [Fintype κ] [Fintype κ'] (c : κ → κ' → ℤ)
    {g : MRing (fun _ : Unit => κ)} {d : Unit → ℕ} (hg : IsMultiHomog g d) :
    IsMultiHomog (aeval (fun p : Σ _ : Unit, κ => ∑ i, C (c p.2 i) * X (⟨(), i⟩ : Σ _ : Unit, κ')) g) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isMultiHomog_aeval_linear» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_aeval_linear_c23a477bf07d
