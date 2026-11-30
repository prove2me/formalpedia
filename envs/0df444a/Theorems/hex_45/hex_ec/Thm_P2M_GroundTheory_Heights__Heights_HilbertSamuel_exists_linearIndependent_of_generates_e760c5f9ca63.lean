-- Prove2me | Theorems.hex_45.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_linearIndependent_of_generates_e760c5f9ca63
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_linearIndependent_of_generates_e760c5f9ca63
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:36:56.370782+00:00
-- url     : https://prove2.me/theorems/45ec1300-366d-5b21-8554-e6aa5e3038eb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel exists linear Independent of generates e760c5f9ca63: P2 M Ground Theory Heights  Heights Hilbert Samuel exists linear Independent of generates e760c5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel exists linear Independent of generates e760c5f9ca63 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel exists linear Independent of generates e760c5f9ca63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsLinearIndependentOfGenerates.lean#L53-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsLinearIndependentOfGenerates.lean#L53-L98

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
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_linearIndependent_of_generates_e760c5f9ca63 (y : (Σ k, ι k) → Ω) (n : K → ℤ) {ι' : Type} [Fintype ι']
    (x' : ι' → Ω) (hmem : ∀ j, x' j ∈ chartLat y n 1) (hgen : KH.GeneratesOn y n x')
    (hbir : Birational (fun p : Σ _ : Unit, ι' => x' p.2)) :
    ∃ (ι'' : Type) (_ : Fintype ι'') (x'' : ι'' → Ω), (∀ j, x'' j ∈ chartLat y n 1) ∧
      LinearIndependent ℤ x'' ∧ KH.GeneratesOn y n x'' ∧ Birational (fun p : Σ _ : Unit, ι'' => x'' p.2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«exists_linearIndependent_of_generates» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_linearIndependent_of_generates_e760c5f9ca63
