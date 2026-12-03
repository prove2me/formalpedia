-- Prove2me | Theorems.hex_04.hex_63.Thm_GlobalTheory_BasicOpenLocalExtension_basicOpen_ratio_le
-- name    : GlobalTheory.BasicOpenLocalExtension.basicOpen_ratio_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:01.428488+00:00
-- url     : https://prove2.me/theorems/0463cbda-31b7-59fe-9c6b-686f393fa5d9
-- title:
--   Basic Open Local Extension: basic Open ratio le
-- statement:
--   The Basic Open Local Extension construction uses the basic Open ratio le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L183-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L183-L195

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
open HomogeneousLocalization
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem GlobalTheory.BasicOpenLocalExtension.basicOpen_ratio_le {r a : A} (hr : r ∈ 𝒜 1) (ha : a ∈ 𝒜 1) :
    (Proj 𝒜).basicOpen (ratio 𝒜 hr ha) ≤ Proj.basicOpen 𝒜 a := by sorry
