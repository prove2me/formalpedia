-- Prove2me | Theorems.hex_16.hex_74.Thm_GlobalTheory_FlagPush_LowMul_r_bb
-- name    : GlobalTheory.FlagPush.LowMul.r_bb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:56:59.104292+00:00
-- url     : https://prove2.me/theorems/16749efe-7197-5545-89f2-569268805cf8
-- title:
--   Low Mul: r bb
-- statement:
--   The Low Mul construction uses the r bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorTwoByTwoTriangularProduct.lean#L129-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorTwoByTwoTriangularProduct.lean#L129-L131

import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorTwoByTwoTriangularProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagPush GlobalTheory.FlagPush.LowMul
variable {K : Type} [Field K] {n : ℕ}
variable {a b : Fin n} {L C R : Matrix (Fin n) (Fin n) K}

theorem GlobalTheory.FlagPush.LowMul.r_bb (hab : (b : ℕ) = a + 1) (hC : AL (fun i j => i = a ∧ j = b) C) (hR : Lo R) :
    (C * R) b b = C b b * R b b := by sorry
