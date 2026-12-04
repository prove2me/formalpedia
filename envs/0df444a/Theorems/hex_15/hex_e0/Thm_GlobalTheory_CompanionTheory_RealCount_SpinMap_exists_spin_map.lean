-- Prove2me | Theorems.hex_15.hex_e0.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_exists_spin_map
-- name    : GlobalTheory.CompanionTheory.RealCount.SpinMap.exists_spin_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:31:41.589594+00:00
-- url     : https://prove2.me/theorems/15e06e05-39c5-5eba-ae14-48931bc38b75
-- title:
--   Spin Map: exists spin map
-- statement:
--   The Spin Map construction uses the exists spin map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinTensorHighestWeight.lean#L230-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinTensorHighestWeight.lean#L230-L323

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjointStatement
import Definitions.hex_c2.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LoweringWordsSpanStatement
import Definitions.hex_03.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.SpinMap
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.SpinMap.exists_spin_map : ∀ {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (c : Fin n → Fin n → Matrix ι ι ℂ), IsCliff c →
    ∀ q : ι → ℂ, q ≠ 0 → (∀ a, spinM c a a *ᵥ q = ((-(rhoV n a) : ℝ) : ℂ) • q) →
    (∀ a b, a < b → spinM c b a *ᵥ q = 0) →
    ∀ {Z : Type} [AddCommGroup Z] [Module ℂ Z] (E : Fin n → Fin n → Module.End ℂ Z), Formalism.REAL.GlRel E →
    ∀ (ν : Fin n → ℝ) (z : Z), (∀ a, E a a z = ((ν a - rhoV n a : ℝ) : ℂ) • z) →
    (∀ i j : Fin n, (j : ℕ) = i + 1 → ((E i j) ^ 2) z = 0) →
    ∃ φ : (ι → ℂ) →ₗ[ℂ] Z, φ q = z ∧ (∀ a b, a < b → ∀ f, φ (spinM c a b *ᵥ f) = E a b (φ f)) ∧
      ∀ a f, φ (spinM c a a *ᵥ f) = E a a (φ f) - ((ν a : ℝ) : ℂ) • φ f := by sorry
