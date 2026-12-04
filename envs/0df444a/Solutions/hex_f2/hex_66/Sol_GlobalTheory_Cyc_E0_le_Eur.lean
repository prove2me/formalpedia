-- Prove2me | solution 1 for GlobalTheory.Cyc.E0_le_Eur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:41:19.081582+00:00
-- url     : https://prove2.me/submissions/49ee3cd6-2232-4ce7-98f0-e1495dad30d7

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
open Series Completion
variable {l}
variable (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l)
namespace GlobalTheory.Cyc
theorem _root_.solution : E0 io ≤ Eur io := fun a ha =>
  simpleRoots_subset_Eur io ⟨Polynomial.X - Polynomial.C a, Polynomial.monic_X_sub_C a, fun i => by
    have h := coeff_mem (E0 io) ha 1 0 i
    rwa [pow_one, pow_zero, mul_one] at h,
    by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self],
    by rw [Polynomial.derivative_X_sub_C, Polynomial.eval_one]; exact isUnit_one⟩
end GlobalTheory.Cyc
