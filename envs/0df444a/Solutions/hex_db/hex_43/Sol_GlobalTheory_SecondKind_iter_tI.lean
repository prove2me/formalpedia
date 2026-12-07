-- Prove2me | solution 1 for GlobalTheory.SecondKind.iter_tI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:54:16.688458+00:00
-- url     : https://prove2.me/submissions/fa2e3f96-f6e0-4f0f-a5e2-711812e706ed

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_96.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroFrobVectorResidueZeroProofStatement
import Definitions.hex_18.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZeroStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZeroStatement
import Definitions.hex_da.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfFrobeniusPeriodicMemDeRhamFilZeroStatement
import Definitions.hex_f1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecondKindMatrixMooreDetNeZero
import Theorems.hex_00.hex_b8.Thm_GlobalTheory_SecondKind_phiN_apply
import Theorems.hex_d4.hex_9a.Thm_GlobalTheory_SecondKind_iter_mul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_SecondKind_crisFrobenius_iterate_cyclotomicPeriod
import Theorems.hex_73.hex_63.Thm_GlobalTheory_SecondKind_tI_mul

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
theorem _root_.solution (n : ℕ) : P.φB^[n] (tI P) * ((l : P.R.B) ^ n * P.tB) = 1 := by
  rw [← crisFrobenius_iterate_cyclotomicPeriod, ← iter_mul, tI_mul, ← phiN_apply, map_one]
end GlobalTheory.SecondKind
