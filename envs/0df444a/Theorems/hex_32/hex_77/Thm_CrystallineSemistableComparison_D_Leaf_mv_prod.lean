-- Prove2me | Theorems.hex_32.hex_77.Thm_CrystallineSemistableComparison_D_Leaf_mv_prod
-- name    : CrystallineSemistableComparison.D.Leaf.mv_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:30:29.121999+00:00
-- url     : https://prove2.me/theorems/32777db3-d7a6-54b5-a917-663f254eb9ab
-- title:
--   Leaf: mv prod
-- statement:
--   The Leaf construction uses the mv prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/TensCompl.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/TensCompl.lean#L83-L83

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
import Theorems.hex_30.hex_08.Thm_GlobalTheory_CompanionTheory_SnakeCov_mv_prod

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

theorem CrystallineSemistableComparison.D.Leaf.mv_prod : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A](B₁ : Type) [CommRing B₁] [Algebra A B₁] (B₂ : Type) [CommRing B₂] [Algebra A B₂] (D : Type) [CommRing D] [Algebra A D] (r : ℕ → A) (ρ₁ : B₁ →ₐ[A] D) (ρ₂ : B₂ →ₐ[A] D), IsRt p r → Pf p D → (∀ y, ∃ b₁ b₂, y = ρ₁ b₁ - ρ₂ b₂) → (∀ (K : Type) [CommRing K] [Algebra A K], Pf p K → (∀ a : K, ((1 : B₁) ⊗ₜ[A] a) = 0 → ((1 : B₂) ⊗ₜ[A] a) = 0 → ∀ k, r k • a = 0) ∧ ∀ (w₁ : B₁ ⊗[A] K) (w₂ : B₂ ⊗[A] K), Algebra.TensorProduct.map ρ₁ (AlgHom.id A K) w₁ = Algebra.TensorProduct.map ρ₂ (AlgHom.id A K) w₂ → ∃ a : K, w₁ = (1 : B₁) ⊗ₜ[A] a ∧ w₂ = (1 : B₂) ⊗ₜ[A] a) → Cov p r (B₁ × B₂) := by sorry
