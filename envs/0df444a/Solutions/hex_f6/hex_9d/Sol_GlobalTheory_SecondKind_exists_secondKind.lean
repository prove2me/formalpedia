-- Prove2me | solution 1 for GlobalTheory.SecondKind.exists_secondKind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:15:38.890317+00:00
-- url     : https://prove2.me/submissions/1e9a619e-7446-43cb-b1c4-bb0b1af37f79

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_96.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroFrobVectorResidueZeroProofStatement
import Definitions.hex_18.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZeroStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZeroStatement
import Definitions.hex_da.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfFrobeniusPeriodicMemDeRhamFilZeroStatement
import Definitions.hex_f1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecondKindMatrixMooreDetNeZero
import Theorems.hex_8b.hex_31.Thm_GlobalTheory_SecondKind_dep_false
import Theorems.hex_d5.hex_d1.Thm_GlobalTheory_T_bcrisPlus_frobeniusStable_subring_in_filZero
import Theorems.hex_67.hex_d8.Thm_GlobalTheory_T_existsNonzeroFrobVectorResidueZero_proof
import Theorems.hex_cc.hex_18.Thm_GlobalTheory_T_mooreDeterminant_crisPlus_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.SecondKind
namespace GlobalTheory.SecondKind
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (h : ℕ), 2 ≤ h → ∀ lam : Fin h → P.R.BdR, (∀ j, lam j ∈ Fil P 0) → (∀ c : Fin h → ℚ_[l], ∑ j, c j • lam j ∈ Fil P 1 → c = 0) → ∃ a : Fin h → P.R.B, (∀ j, P.φB^[h] (a j) = (l : P.R.B) * a j) ∧ (∀ (i : ℕ) j, ev P i (a j) ∈ Fil P 0) ∧ (∀ i : Fin h, ∑ j, lam j * ev P i (a j) ∈ Fil P 1) ∧ (Matrix.of fun i j : Fin h => P.φB^[i] (a j)).det ≠ 0 := by
  intro l _ P AI T h hh lam hlam hind
  obtain ⟨a, ha0, haP, haφ, hs⟩ := GlobalTheory.T.existsNonzeroFrobVectorResidueZero_proof l P AI T h hh lam hlam hind
  refine ⟨a, haφ, fun i j => (GlobalTheory.T.bcrisPlus_frobeniusStable_subring_in_filZero l P AI T).2.1 _ (haP j) i, hs, ?_⟩
  by_cases hli : LinearIndependent ℚ_[l] a
  · exact GlobalTheory.T.mooreDeterminant_crisPlus_ne_zero l P AI T h h le_rfl a haP haφ hli
  · exact (dep_false P T h hh lam hlam hind a ha0 haP haφ hs hli).elim
end GlobalTheory.SecondKind
