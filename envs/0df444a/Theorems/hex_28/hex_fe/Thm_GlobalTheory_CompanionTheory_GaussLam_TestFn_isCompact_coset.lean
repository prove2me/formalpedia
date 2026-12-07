-- Prove2me | Theorems.hex_28.hex_fe.Thm_GlobalTheory_CompanionTheory_GaussLam_TestFn_isCompact_coset
-- name    : GlobalTheory.CompanionTheory.GaussLam.TestFn.isCompact_coset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:51.793429+00:00
-- url     : https://prove2.me/theorems/28fe44c4-2a63-572b-a6b9-61d50a851be1
-- title:
--   Test Fn: is Compact coset
-- statement:
--   The Test Fn construction uses the is Compact coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean#L20-L29

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_5e.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzZetaSeparatingCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.TestFn
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GaussLam.TestFn.isCompact_coset {V : Set Fˣ} (hV : IsCompact V) (a : Fˣ) : IsCompact (coset V a) := by sorry
