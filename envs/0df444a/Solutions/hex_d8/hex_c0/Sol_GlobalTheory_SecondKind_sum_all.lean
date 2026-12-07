-- Prove2me | solution 1 for GlobalTheory.SecondKind.sum_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:56:01.677502+00:00
-- url     : https://prove2.me/submissions/1169fc56-2fb0-464e-91cd-492fa2abc1e0

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_96.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroFrobVectorResidueZeroProofStatement
import Definitions.hex_18.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZeroStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZeroStatement
import Definitions.hex_da.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfFrobeniusPeriodicMemDeRhamFilZeroStatement
import Definitions.hex_f1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecondKindMatrixMooreDetNeZero
import Theorems.hex_39.hex_e6.Thm_GlobalTheory_SecondKind_fil_natCast_mul
import Theorems.hex_e7.hex_51.Thm_GlobalTheory_SecondKind_ev_shift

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
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
namespace GlobalTheory.SecondKind
theorem _root_.solution (h : ℕ) (hh : 0 < h) (lam : Fin h → P.R.BdR) (a : Fin h → P.R.B)
    (haφ : ∀ j, P.φB^[h] (a j) = (l : P.R.B) * a j)
    (hs : ∀ i : Fin h, ∑ j, lam j * ev P i (a j) ∈ Fil P 1) (i : ℕ) :
    ∑ j, lam j * ev P i (a j) ∈ Fil P 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i < h
    · exact hs ⟨i, hi⟩
    · have e : i = (i - h) + h := by omega
      have : ∑ j, lam j * ev P i (a j) = (l : P.R.BdR) * ∑ j, lam j * ev P (i - h) (a j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [e, ev_shift P h (i - h) (a j) (haφ j), Nat.add_sub_cancel]; ring
      rw [this]
      exact fil_natCast_mul P l (ih (i - h) (by omega))
end GlobalTheory.SecondKind
