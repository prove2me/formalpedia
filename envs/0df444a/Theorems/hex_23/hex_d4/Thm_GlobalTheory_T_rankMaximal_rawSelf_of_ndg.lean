-- Prove2me | Theorems.hex_23.hex_d4.Thm_GlobalTheory_T_rankMaximal_rawSelf_of_ndg
-- name    : GlobalTheory.T.rankMaximal_rawSelf_of_ndg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:47:59.762986+00:00
-- url     : https://prove2.me/theorems/23d43870-7536-5319-8fc7-05fbd1de6844
-- title:
--   T: rank Maximal raw Self of ndg
-- statement:
--   The T construction uses the rank Maximal raw Self of ndg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RowConditionTwoSelfConjugateOfNonDegenerateStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RowConditionTwoSelfConjugateOfNonDegenerateStatement.lean#L9-L10

import Mathlib
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowConditionTwoSelfConjugateOfNonDegenerate
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_01.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowConditionTwoSelfConjugateOfNonDegenerateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rankMaximal_rawSelf_of_ndg : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ) (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (I0 : Type) [Fintype I0] (p : SelfData Y d I0), NDG Y → ∀ Hc : ∀ g, (Y.rawSelf p).CartHyp V g, RawChart.RankMaximalCondition Hc := by sorry
