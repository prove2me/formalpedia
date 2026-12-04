-- Prove2me | solution 1 for GlobalTheory.FrobDescent.piR_add_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:46:05.90217+00:00
-- url     : https://prove2.me/submissions/a1480889-7d09-491c-a114-afdfa3db718b

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_84.hex_3f.Thm_P2M_GlobalTheory_FrobDescent__root_pow_acb1d9ad208b
import Theorems.hex_90.hex_2a.Thm_GlobalTheory_Decompl_piR_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.FrobDescent
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (LL : FinExt l) (s : ℕ) :
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l (WittVector.teichmuller l AI.ε) : RW LL) =
      (piR AI LL s + 1) ^ l ^ s := by
  have h1 : piR AI LL s + 1 =
      (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l (WittVector.teichmuller l (AI.εroot s)) := by
    rw [piR_eq, Algebra.TensorProduct.one_def, ← TensorProduct.tmul_add, piW, map_sub, map_one,
      sub_add_cancel]
  rw [h1, Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow, ← map_pow, εroot_pow]
end GlobalTheory.FrobDescent
