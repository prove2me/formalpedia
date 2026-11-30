-- Prove2me | solution 1 for GlobalTheory.CuspCoef.blk_two_stdSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:12:55.993448+00:00
-- url     : https://prove2.me/submissions/3933ac3b-bb53-4dfd-a78e-207374b7e705

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CuspCoef
theorem _root_.solution {N r t : ℕ} (h : r + t = N) (i : Fin N) :
    blk (two (stdSum h)) i = decide (r ≤ (i : ℕ)) := by
  by_cases hi : (i : ℕ) < r
  · have e : i = two (stdSum h) ⟨false, (⟨i, hi⟩ : Fin r)⟩ := Fin.ext (by simp)
    conv_lhs => rw [e]
    rw [blk_apply]
    simp only [Bool.false_eq, decide_eq_false_iff_not, not_le]
    exact hi
  · have e : i = two (stdSum h) ⟨true, (⟨i - r, by omega⟩ : Fin t)⟩ := Fin.ext (by simp; omega)
    conv_lhs => rw [e]
    rw [blk_apply]
    simp only [Bool.true_eq, decide_eq_true_eq]
    omega
end GlobalTheory.CuspCoef
