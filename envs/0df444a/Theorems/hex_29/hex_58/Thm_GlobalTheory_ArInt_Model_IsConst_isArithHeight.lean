-- Prove2me | Theorems.hex_29.hex_58.Thm_GlobalTheory_ArInt_Model_IsConst_isArithHeight
-- name    : GlobalTheory.ArInt.Model.IsConst.isArithHeight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:50:53.802378+00:00
-- url     : https://prove2.me/theorems/29587900-db3a-5c4c-901c-35292b9991bc
-- title:
--   Is Const: is Arith Height
-- statement:
--   The Is Const construction uses the is Arith Height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenericPointAsIdeal.lean#L49-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenericPointAsIdeal.lean#L49-L91

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArithBase GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ArInt.Model
variable {L M : HermLB (𝟙 (Sp ℤ))} {s t : ℝ}
open Classical

theorem GlobalTheory.ArInt.Model.IsConst.isArithHeight (h : IsConst L t) : L.IsArithHeight fun x =>
    if x.asIdeal = ⊥ then t else Real.log (Nat.card (ℤ ⧸ x.asIdeal)) := by sorry
