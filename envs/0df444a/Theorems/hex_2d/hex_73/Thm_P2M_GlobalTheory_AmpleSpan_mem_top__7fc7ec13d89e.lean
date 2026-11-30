-- Prove2me | Theorems.hex_2d.hex_73.Thm_P2M_GlobalTheory_AmpleSpan_mem_top__7fc7ec13d89e
-- name    : P2M_GlobalTheory_AmpleSpan_mem_top__7fc7ec13d89e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:40:28.521668+00:00
-- url     : https://prove2.me/theorems/2d730131-2afa-4189-8713-098581a9a428
-- title:
--   P2 M Global Theory Ample Span mem top  7fc7ec13d89e: P2 M Global Theory Ample Span mem top  7fc7ec13d89e
-- statement:
--   The P2 M Global Theory Ample Span mem top  7fc7ec13d89e construction uses the P2 M Global Theory Ample Span mem top  7fc7ec13d89e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L132-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L132-L132

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}

theorem P2M_GlobalTheory_AmpleSpan_mem_top__7fc7ec13d89e (x : X) : x ∈ (⊤ : X.Opens) := by sorry

alias «GlobalTheory».«AmpleSpan».«mem_top'» := P2M_GlobalTheory_AmpleSpan_mem_top__7fc7ec13d89e
