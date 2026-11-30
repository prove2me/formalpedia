-- Prove2me | Theorems.hex_41.hex_af.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_mtw_zero_rho
-- name    : GlobalTheory.CompanionTheory.LeibOrd.GLZero.mtw_zero_rho
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:23.005054+00:00
-- url     : https://prove2.me/theorems/41afb296-ce92-5170-868d-80c8fe7b303e
-- title:
--   GLZero: mtw zero rho
-- statement:
--   The GLZero construction uses the mtw zero rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductLeftRankZero.lean#L191-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductLeftRankZero.lean#L191-L193

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ee.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
import Definitions.hex_e9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.GLZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LeibOrd.GLZero.mtw_zero_rho {n : ℕ} (τ : MRep k n) : (mtw τ (((0 : ℕ) : ℝ) / 2)).ρ = τ.ρ := by sorry
