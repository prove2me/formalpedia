-- Prove2me | Theorems.hex_43.hex_a0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_mulVec__5495b71fa929
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_mulVec__5495b71fa929
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:52.383092+00:00
-- url     : https://prove2.me/theorems/43a0b79d-65f8-50da-b694-1b40ff5528f2
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH herm C mul Vec  5495b71fa929: P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH herm C mul Vec  5495b71fa929
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH herm C mul Vec  5495b71fa929 construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections UH herm C mul Vec  5495b71fa929 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmB.lean#L18-L24

import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_61.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmB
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_mulVec__5495b71fa929 (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (x : Matrix (Fin r) (Fin r) ℂ) (y v : Fin r → ℂ) :
    hermC τ G (x.mulVec y) v = ∑ a, y a * hermC τ G (col x a) v := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«UH».«hermC_mulVec'» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_mulVec__5495b71fa929
