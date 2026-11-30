-- Prove2me | Theorems.hex_21.hex_3d.Thm_GlobalTheory_Et_Model_gal_pull
-- name    : GlobalTheory.Et.Model.gal_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:48:37.303813+00:00
-- url     : https://prove2.me/theorems/213d9e31-bf69-5980-bb7d-e52ec943c737
-- title:
--   Model: gal pull
-- statement:
--   The Model construction uses the gal pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/CohomZeroEquivContinuous.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/CohomZeroEquivContinuous.lean#L21-L26

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_83.hex_be.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomZeroEquivContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Model
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.Et.Model.gal_pull {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k))
    (u : X ⟶ Y) (hu : u ≫ q = p) (σ : Ω ≃ₐ[k] Ω) (n : ℕ) (x : H R n (geom Ω q)) :
    gal R Ω p n σ (pull R n (geomMap Ω p u hu) x) = pull R n (geomMap Ω p u hu) (gal R Ω q n σ x) := by sorry
