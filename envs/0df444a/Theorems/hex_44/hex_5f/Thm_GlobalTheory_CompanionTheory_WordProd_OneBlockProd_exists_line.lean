-- Prove2me | Theorems.hex_44.hex_5f.Thm_GlobalTheory_CompanionTheory_WordProd_OneBlockProd_exists_line
-- name    : GlobalTheory.CompanionTheory.WordProd.OneBlockProd.exists_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:27:08.096702+00:00
-- url     : https://prove2.me/theorems/445facfc-cbac-5ad5-bc40-950c3f869fc2
-- title:
--   One Block Prod: exists line
-- statement:
--   The One Block Prod construction uses the exists line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiProductSingleFactorEquiv.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiProductSingleFactorEquiv.lean#L64-L80

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiProductSingleFactorEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordProd GlobalTheory.CompanionTheory.WordProd.OneBlockProd

theorem GlobalTheory.CompanionTheory.WordProd.OneBlockProd.exists_line {G V : Type} [Group G] [Subsingleton G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (hirr : π.IsIrreducible) : ∃ v : V, v ≠ 0 ∧ ∀ w, ∃ a : ℂ, a • v = w := by sorry
