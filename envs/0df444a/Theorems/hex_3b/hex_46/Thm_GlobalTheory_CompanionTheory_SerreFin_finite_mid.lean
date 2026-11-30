-- Prove2me | Theorems.hex_3b.hex_46.Thm_GlobalTheory_CompanionTheory_SerreFin_finite_mid
-- name    : GlobalTheory.CompanionTheory.SerreFin.finite_mid
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:38.548647+00:00
-- url     : https://prove2.me/theorems/3b461680-a2a6-556f-afb9-91eeeaeb4cd8
-- title:
--   Serre Fin: finite mid
-- statement:
--   The Serre Fin construction uses the finite mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteModulesSerreClass.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteModulesSerreClass.lean#L10-L20

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_25.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModulesSerreClass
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SerreFin

theorem GlobalTheory.CompanionTheory.SerreFin.finite_mid {R : Type} [CommRing R] [IsNoetherianRing R] {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (h : Function.Exact f g)
    [Module.Finite R M₁] [Module.Finite R M₃] : Module.Finite R M₂ := by sorry
