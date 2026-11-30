-- Prove2me | Theorems.hex_47.hex_8d.Thm_GlobalTheory_Published_LandherrModel_three_ne_sq_add_sq
-- name    : GlobalTheory.Published.LandherrModel.three_ne_sq_add_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:01:30.054277+00:00
-- url     : https://prove2.me/theorems/478de920-afda-483e-897c-b3a67e047f24
-- title:
--   Landherr Model: three ne sq add sq
-- statement:
--   The Landherr Model construction uses the three ne sq add sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ThreeNeSqAddSq.lean#L66-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ThreeNeSqAddSq.lean#L66-L90

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_46.hex_3d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LandherrModel

theorem GlobalTheory.Published.LandherrModel.three_ne_sq_add_sq (a b : ℚ) : (3 : ℚ) ≠ a ^ 2 + b ^ 2 := by sorry
