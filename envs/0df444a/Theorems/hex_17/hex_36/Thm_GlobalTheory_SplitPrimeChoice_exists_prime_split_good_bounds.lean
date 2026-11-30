-- Prove2me | Theorems.hex_17.hex_36.Thm_GlobalTheory_SplitPrimeChoice_exists_prime_split_good_bounds
-- name    : GlobalTheory.SplitPrimeChoice.exists_prime_split_good_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:08:18.773141+00:00
-- url     : https://prove2.me/theorems/1736ef8a-4839-5d54-8118-5b2a1c99825c
-- title:
--   Split Prime Choice: exists prime split good bounds
-- statement:
--   The Split Prime Choice construction uses the exists prime split good bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeSevenModSixteenGood.lean#L203-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeSevenModSixteenGood.lean#L203-L346

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_20.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadCharsCountOfDensity
import Definitions.hex_5d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GChiApproximationSumStatement
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_88.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSumStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_15.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeSevenModSixteenGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitPrimeChoice
set_option maxHeartbeats 1000000

theorem GlobalTheory.SplitPrimeChoice.exists_prime_split_good_bounds : GlobalTheory.Mem.An.ExplZeta → GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne → GlobalTheory.Mem.An.ZeroCount → Formalism.ZeroFreeDirichlet.ZFRDirichlet → GlobalTheory.Mem.An.TZRat → GlobalTheory.Mem.An.PageThm → GlobalTheory.Mem.An.Jutila → ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x₀ C : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ q : ℕ, q.Prime → q % 8 = 3 → Real.sqrt (GlobalTheoryTheory.X1 x eps) < q → (q : ℝ) ≤ GlobalTheoryTheory.X1 x eps → ∃ d : ℕ, d.Prime ∧ d % 16 = 7 ∧ Real.sqrt (GlobalTheoryTheory.X2 x eps) < d ∧ (d : ℝ) ≤ GlobalTheoryTheory.X2 x eps ∧ GlobalTheoryTheory.kronSym (-(d : ℤ)) q = 1 ∧ (∀ p : ℕ, p.Prime → (p : ℝ) ≤ x ^ (eps / 5) → GlobalTheoryTheory.kronSym (-(d : ℤ)) p = 1) ∧ (∀ i k : Fin 2, GoodAllFor (8 * GlobalTheoryTheory.X1 x eps * GlobalTheoryTheory.X2 x eps) (fun a => GlobalTheoryTheory.chi8 a ^ k.1 * GlobalTheoryTheory.chDir d a * GlobalTheoryTheory.psDir q a ^ i.1) (8 * q * d)) ∧ BoundsAtX x eps C (GlobalTheoryTheory.chDir d) (8 * q * d) ∧ BoundsAtX x eps C (fun a => GlobalTheoryTheory.chDir d a * GlobalTheoryTheory.psDir q a) (8 * q * d) := by sorry
