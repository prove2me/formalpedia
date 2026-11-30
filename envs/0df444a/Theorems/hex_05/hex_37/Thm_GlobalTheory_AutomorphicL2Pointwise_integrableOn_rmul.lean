-- Prove2me | Theorems.hex_05.hex_37.Thm_GlobalTheory_AutomorphicL2Pointwise_integrableOn_rmul
-- name    : GlobalTheory.AutomorphicL2Pointwise.integrableOn_rmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:49:31.150829+00:00
-- url     : https://prove2.me/theorems/053767ba-70c3-5feb-a9b2-2855a342df7a
-- title:
--   Automorphic L2 Pointwise: integrable On rmul
-- statement:
--   The Automorphic L2 Pointwise construction uses the integrable On rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SetIntegralNormRmulLe.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SetIntegralNormRmulLe.lean#L13-L15

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.AutomorphicL2Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G}
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {f : G → ℂ}

theorem GlobalTheory.AutomorphicL2Pointwise.integrableOn_rmul (F : L2 Γ μ) (y : G) {s : Set (Quot Γ)} (hs : quotMeasure Γ μ s ≠ ⊤) :
    IntegrableOn (fun q => F (rmul Γ y q)) s (quotMeasure Γ μ) := by sorry
