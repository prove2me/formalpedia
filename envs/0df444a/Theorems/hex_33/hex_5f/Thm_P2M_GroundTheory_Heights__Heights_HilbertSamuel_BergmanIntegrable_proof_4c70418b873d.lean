-- Prove2me | Theorems.hex_33.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_proof_4c70418b873d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_proof_4c70418b873d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:18:16.350625+00:00
-- url     : https://prove2.me/theorems/335ff783-ba0c-5917-80bd-30b0fafe8cf9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Integrable proof 4c70418b873d: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Integrable proof 4c70418b873d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Integrable proof 4c70418b873d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Integrable proof 4c70418b873d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanIntegrable.lean#L168-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanIntegrable.lean#L168-L175

import Mathlib
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_08.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanSectionPairing
import Definitions.hex_46.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanIntegrable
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M SectionPairing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
variable (V : Submodule ℂ (Fin A.n → X → ℂ))
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (W : Weight L) (dV : SmoothVolume A) (n : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_proof_4c70418b873d : BergmanIntegrable.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanIntegrable».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_proof_4c70418b873d
