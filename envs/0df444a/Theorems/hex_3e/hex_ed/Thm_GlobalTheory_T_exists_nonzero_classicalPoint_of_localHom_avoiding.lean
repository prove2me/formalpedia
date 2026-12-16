-- Prove2me | Theorems.hex_3e.hex_ed.Thm_GlobalTheory_T_exists_nonzero_classicalPoint_of_localHom_avoiding
-- name    : GlobalTheory.T.exists_nonzero_classicalPoint_of_localHom_avoiding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:26:33.23748+00:00
-- url     : https://prove2.me/theorems/3eedb75b-c5f5-5997-a514-97377f85b1b6
-- title:
--   T: exists nonzero classical Point of local Hom avoiding
-- statement:
--   The T construction uses the exists nonzero classical Point of local Hom avoiding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroClassicalPointOfLocalHomAvoidingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroClassicalPointOfLocalHomAvoidingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_36.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroClassicalPointOfLocalHomAvoiding
import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeSpanSupPow
import Definitions.hex_d8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroClassicalPointOfLocalHomAvoidingStatement
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_nonzero_classicalPoint_of_localHom_avoiding : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) (U : M.Z.Opens), (U : Set M.Z).Nonempty → ∀ x : M.Z, ∃ s : M.O x, s ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (χ : M.O x →+* OO p), IsLocalHom χ → χ s ≠ 0 → ∃ y : Sp (OO p) ⟶ M.Z, M.Cen U x y ∧ ∀ a : M.O x, M.val (gPt p ≫ y) a = ((χ a : OO p) : PadicAlgCl p) := by sorry
