-- Prove2me | Theorems.hex_24.hex_64.Thm_CrystallineSemistableComparison_D_Leaf_tens_exact
-- name    : CrystallineSemistableComparison.D.Leaf.tens_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:30:40.376409+00:00
-- url     : https://prove2.me/theorems/24647838-a65d-5a15-93a9-56c100c7d68e
-- title:
--   Leaf: tens exact
-- statement:
--   The Leaf construction uses the tens exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/TensCompl.lean#L145-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/TensCompl.lean#L145-L145

import Mathlib
import Definitions.hex_ec.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRingHomPowPrimePow
import Definitions.hex_0f.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfFacts
import Definitions.hex_1f.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WpPf
import Definitions.hex_68.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorProduct
import Definitions.hex_e0.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPQ
import Definitions.hex_61.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PqLift
import Definitions.hex_f8.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorGeneratedLift
import Definitions.hex_80.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PqBaseChangePolynomial
import Definitions.hex_c2.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitTZpow
import Definitions.hex_54.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqCOfToLaurentEqInvert
import Definitions.hex_97.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqZeroOfCPowMemSpan
import Definitions.hex_f0.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConstOfRhoEq
import Definitions.hex_de.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentEqToLaurentSubInvert
import Definitions.hex_c2.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulSmulMemRange
import Definitions.hex_82.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdLeftEqRTensor
import Definitions.hex_9c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFgTmulEqZero
import Definitions.hex_9c.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneTmulMemRangeIff
import Definitions.hex_32.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovOfAlgHom
import Definitions.hex_f8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodBaseChange
import Definitions.hex_ee.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CancelLTensor
import Definitions.hex_ab.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusPowerSolutionLift
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectFrobeniusRootSolution
import Definitions.hex_f6.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRetraction
import Definitions.hex_61.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsKill
import Definitions.hex_dc.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectedSystemTrR
import Definitions.hex_f4.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SolvAtStage
import Definitions.hex_a2.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AicValOfIsColim
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorsQuot
import Definitions.hex_31.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompletionComplete
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfOfIsCompl
import Definitions.hex_00.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplExistsUnique
import Definitions.hex_bf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValThree
import Definitions.hex_31.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplVal
import Definitions.hex_b9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEvalEqProdOfNatDegreeEq
import Definitions.hex_79.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulProdCongr
import Definitions.hex_70.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HenselPolynomialRefinement
import Definitions.hex_b9.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemPowSmulTopIff
import Definitions.hex_97.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsWP
import Definitions.hex_9b.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveAlgebraMapZero
import Definitions.hex_60.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AltAlt
import Definitions.hex_bd.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WpHomotopy
import Definitions.hex_a3.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftCommLTensorNatural
import Definitions.hex_4a.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorPunitEqZero
import Definitions.hex_fa.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfLTensorSubtypeEqZero
import Definitions.hex_aa.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMemRangeLTensorOfLTensorEqZero
import Definitions.hex_7a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TmulEqZeroOfMemSpan
import Definitions.hex_41.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofaceRel
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TensCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.D CrystallineSemistableComparison.D.Leaf

theorem CrystallineSemistableComparison.D.Leaf.tens_exact : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] (r : ℕ → R) (N : Type) [AddCommGroup N] [Module R N] (K₀ : Type) [AddCommGroup K₀] [Module R K₀] (K₁ : Type) [AddCommGroup K₁] [Module R K₁] (K₂ : Type) [AddCommGroup K₂] [Module R K₂] (K₃ : Type) [AddCommGroup K₃] [Module R K₃] (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂) (d₂ : K₂ →ₗ[R] K₃), IsRt p r → (∀ z, d₂ (d₁ z) = 0) → (∀ z, d₁ z = 0 → ∀ k, r k • z ∈ LinearMap.range d₀) → (∀ z, d₂ z = 0 → ∀ k, r k • z ∈ LinearMap.range d₁) → (∀ (a : R) (x : K₃), a ≠ 0 → a • x = 0 → ∀ k, r k • x = 0) → ∀ w : N ⊗[R] K₁, d₁.lTensor N w = 0 → ∀ k, r k • w ∈ LinearMap.range (d₀.lTensor N) := by sorry
