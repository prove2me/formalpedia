-- Prove2me | solution 1 for GlobalTheory.PMon.monV_eq_zero_iff_exists_crisIncl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:08:49.382485+00:00
-- url     : https://prove2.me/submissions/2fb481f3-3805-4ace-b548-b3d4854dcdee

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonVEqZeroIffMemRangeCrisIncl
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonVEqZeroIffExistsCrisIncl
import Theorems.hex_0b.hex_21.Thm_GlobalTheory_Pst_monV_eq_zero_iff_mem_range_crisIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (z : V ⊗[ℚ_[l]] Bst P), monV P ℚ_[l] V z = 0 ↔ ∃ w, crisIncl P ℚ_[l] V w = z := by
  exact fun _ _ P V _ _ z => monV_eq_zero_iff_mem_range_crisIncl P _ V z
