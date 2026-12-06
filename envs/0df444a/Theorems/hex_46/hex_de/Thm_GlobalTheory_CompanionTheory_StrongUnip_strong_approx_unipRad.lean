-- Prove2me | Theorems.hex_46.hex_de.Thm_GlobalTheory_CompanionTheory_StrongUnip_strong_approx_unipRad
-- name    : GlobalTheory.CompanionTheory.StrongUnip.strong_approx_unipRad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:21:06.917619+00:00
-- url     : https://prove2.me/theorems/46de512c-7c49-5fbe-a952-c20ba42573da
-- title:
--   Strong Unip: strong approx unip Rad
-- statement:
--   The Strong Unip construction uses the strong approx unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentRadicalCompactFundamentalDomain.lean#L64-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentRadicalCompactFundamentalDomain.lean#L64-L156

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_cf.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactModNearOfFiltration
import Definitions.hex_9c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalCompactFundamentalDomain
import Theorems.hex_69.hex_5a.Thm_GlobalTheory_Mem_UnipCocompact_fam_st
import Theorems.hex_b2.hex_be.Thm_GlobalTheory_UnipFlagCore_fam_st

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StrongUnip
open GlobalTheory.UnipFlagCore (fam wt raise fam_st)
open GlobalTheory.UAut

theorem GlobalTheory.CompanionTheory.StrongUnip.strong_approx_unipRad : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (k : ℕ) (Cc : Matrix (Fin n) (Fin k) E), GlobalTheory.UAut.IsIsoCols σ J Cc → ∀ W ∈ 𝓝 (1 : GFin σ J), ∃ Q : Set (GAd σ J), IsCompact Q ∧ ∀ m ∈ unipRad σ J Cc, ∃ γ ∈ ratPts σ J, ∃ q ∈ Q, q ∈ unipRad σ J Cc ∧ projFin σ J q ∈ W ∧ m = γ * q := by sorry
