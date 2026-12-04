-- Prove2me | Theorems.hex_3a.hex_e2.Thm_GlobalTheory_CompanionTheory_BasisBase_core_expand
-- name    : GlobalTheory.CompanionTheory.BasisBase.core_expand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:08:52.608401+00:00
-- url     : https://prove2.me/theorems/3ae21c66-52bb-5c66-bc7f-e8d2ca66d975
-- title:
--   Basis Base: core expand
-- statement:
--   The Basis Base construction uses the core expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasisBOfBcOn.lean#L110-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasisBOfBcOn.lean#L110-L123

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_75.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverFieldStatement
import Definitions.hex_b9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZKApply
import Definitions.hex_06.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPullBasisFiltrationStatement
import Definitions.hex_71.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientFiltrationBijectiveOfCoverStatement
import Definitions.hex_54.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasisBOfBcOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasisBase
universe w w'

theorem GlobalTheory.CompanionTheory.BasisBase.core_expand {K B : Type} [Field K] [CommRing B] [Algebra K B] {I : Ideal B} {γ : DividedPowers I} {m : ℕ}
    (S : GrSplit K γ m) {V : Type w'} [AddCommGroup V] [Module K V] {W : Type w'} {Y : Type w'} [AddCommGroup W] [Module B W]
    [AddCommGroup Y] {M : Fin m → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (e : ∀ i, V →ₗ[K] M i) (μ : V → W) (qo : W →+ Y) {f : ∀ i, S.N i → M i → Y}
    (G : (∀ i, S.N i ⊗[K] M i) ≃+ Y) (hG : ∀ i n x, G (Pi.single i (n ⊗ₜ x)) = f i n x)
    (hf : ∀ i n x, f i n (e i x) = qo (S.ν i n • μ x)) {a : ℕ} (b : Fin a → V) (n : ∀ i, Fin a → S.N i) :
    qo (∑ t, (∑ i, S.ν i (n i t)) • μ (b t)) = G fun i => ∑ t, n i t ⊗ₜ[K] e i (b t) := by sorry
