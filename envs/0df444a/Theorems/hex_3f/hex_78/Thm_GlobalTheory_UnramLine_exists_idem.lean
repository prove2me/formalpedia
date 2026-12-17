-- Prove2me | Theorems.hex_3f.hex_78.Thm_GlobalTheory_UnramLine_exists_idem
-- name    : GlobalTheory.UnramLine.exists_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:29:33.047268+00:00
-- url     : https://prove2.me/theorems/3f78dbc3-035f-5c61-85f4-3c9eaf3e5dc0
-- title:
--   Unram Line: exists idem
-- statement:
--   The Unram Line construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LnStepInlEqInr.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LnStepInlEqInr.lean#L18-L22

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDescendingLetterChain
import Definitions.hex_08.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombinationStatement
import Definitions.hex_be.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamLatticeTangentCombinationStatement
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeTangentCombinationStatement
import Definitions.hex_13.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepInlEqInr
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_LevCover_exists_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ShFam.Pad
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramLine

theorem GlobalTheory.UnramLine.exists_idem : ∀ (E : Type) [Field E] [NumberField E] (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] (p : ℕ), p.Prime → ‖(p : C)‖ < 1 → ¬ p ∣ (NumberField.discr E).natAbs →
    ∀ σ : E →+* C, ∃ (n : ℕ) (a : Fin n → 𝓞 E) (c : Fin n → C), (∀ j, ‖c j‖ ≤ 1) ∧
      ∑ j, c j * σ (a j : E) = 1 ∧ ∀ φ : E →+* C, φ ≠ σ → ∑ j, c j * φ (a j : E) = 0 := by sorry
