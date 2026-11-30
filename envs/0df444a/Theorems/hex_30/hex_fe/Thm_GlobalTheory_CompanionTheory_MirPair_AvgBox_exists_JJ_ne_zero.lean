-- Prove2me | Theorems.hex_30.hex_fe.Thm_GlobalTheory_CompanionTheory_MirPair_AvgBox_exists_JJ_ne_zero
-- name    : GlobalTheory.CompanionTheory.MirPair.AvgBox.exists_JJ_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:29:48.673133+00:00
-- url     : https://prove2.me/theorems/30fea281-dbe4-5dc5-b733-d3ebaa866d3d
-- title:
--   Avg Box: exists JJ ne zero
-- statement:
--   The Avg Box construction uses the exists JJ ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicTwistedKernelNonvanishing.lean#L105-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicTwistedKernelNonvanishing.lean#L105-L151

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_79.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSetFiniteCosetRepresentatives
import Definitions.hex_6b.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.MirPair.AvgBox
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.MirPair.AvgBox.exists_JJ_ne_zero : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure] (ψ : AddChar k Circle) {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (T : Representation ℂ (Mir k (n + 1)) V) (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ), Continuous ψ → IsSmooth T → (∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0) → ∀ v : V, v ∉ twKer T (MirUin k (n + 1)) (mirChar k ψ n) → ∃ t₀ : kˣ, ∀ t : kˣ, valuation k (t₀ : k) ≤ valuation k (t : k) → ∃ v', JJ ν ψ T B (box (n + 1) t : Set (Fin (n + 1) → k)) v v' ≠ 0 := by sorry
