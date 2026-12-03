-- Prove2me | Theorems.hex_1d.hex_38.Thm_GlobalTheory_BasicOpenLocalExtension_exists_glue
-- name    : GlobalTheory.BasicOpenLocalExtension.exists_glue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:03.205787+00:00
-- url     : https://prove2.me/theorems/1d38c1b1-5d89-5ef4-a468-fd83af0fa442
-- title:
--   Basic Open Local Extension: exists glue
-- statement:
--   The Basic Open Local Extension construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L11-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L11-L40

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

theorem GlobalTheory.BasicOpenLocalExtension.exists_glue {T X Y : Scheme.{0}} [IsReduced Y] [X.IsSeparated] (j : T ⟶ Y) [IsDominant j]
    (g : T ⟶ X) {ι : Type} (V : ι → Y.Opens) (hV : IsOpenCover V) (h : ∀ i, (V i).toScheme ⟶ X)
    (hh : ∀ i, j ∣_ V i ≫ h i = (j ⁻¹ᵁ V i).ι ≫ g) : ∃ π : Y ⟶ X, j ≫ π = g := by sorry
