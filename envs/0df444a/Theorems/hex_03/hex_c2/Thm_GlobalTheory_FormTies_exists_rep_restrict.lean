-- Prove2me | Theorems.hex_03.hex_c2.Thm_GlobalTheory_FormTies_exists_rep_restrict
-- name    : GlobalTheory.FormTies.exists_rep_restrict
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:00:37.135579+00:00
-- url     : https://prove2.me/theorems/03c21ebf-666c-5cee-97d5-509fe10c54e5
-- title:
--   Form Ties: exists rep restrict
-- statement:
--   The Form Ties construction uses the exists rep restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRepIsLevAct.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRepIsLevAct.lean#L17-L24

import Mathlib
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_d3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRepIsLevAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies
open scoped TensorProduct
open GlobalTheory GlobalTheory.FormTies

theorem GlobalTheory.FormTies.exists_rep_restrict {K V G P : Type} [Field K] [AddCommGroup V] [Module K V] [Group G] [Group P] (ℓ : P →* G)
    (a : G → V →ₗ[K] V) (W : Submodule K V) (hW : ∀ g, ∀ f ∈ W, a g f ∈ W) (h1 : ∀ f ∈ W, a 1 f = f)
    (hm : ∀ g g', ∀ f ∈ W, a (g * g') f = a g (a g' f)) :
    ∃ ρ : Representation K P W, ∀ g F, (ρ g F).1 = a (ℓ g) F.1 := by sorry
