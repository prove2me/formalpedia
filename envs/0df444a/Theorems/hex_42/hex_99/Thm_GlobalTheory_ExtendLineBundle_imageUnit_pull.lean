-- Prove2me | Theorems.hex_42.hex_99.Thm_GlobalTheory_ExtendLineBundle_imageUnit_pull
-- name    : GlobalTheory.ExtendLineBundle.imageUnit_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T13:17:22.012781+00:00
-- url     : https://prove2.me/theorems/42996a64-e73d-430e-adfc-df9cd76bf744
-- title:
--   Extend Line Bundle: image Unit pull
-- statement:
--   The Extend Line Bundle construction uses the image Unit pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsLineBundleExtension.lean#L288-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsLineBundleExtension.lean#L288-L290

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.ExtendLineBundle
variable {X Y : Scheme.{0}} [IsIntegral X]
variable (j : Y ⟶ X) [IsOpenImmersion j]
omit [IsIntegral X]

theorem GlobalTheory.ExtendLineBundle.imageUnit_pull (U : X.Opens) (a : Γ(X, U)ˣ) :
    imageUnit j (j ⁻¹ᵁ U) (pullU j U a) = res (Set.image_preimage_subset j U.1) a := by sorry
