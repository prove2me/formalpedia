-- Prove2me | solution 1 for PIW.MassDataColumns.one_add_mul_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:36.994048+00:00
-- url     : https://prove2.me/submissions/af63179f-4f23-409c-b43d-828f472b7692

import Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
import Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}
namespace PIW.MassDataColumns
theorem _root_.solution (N : Matrix (Idx r k) (Idx r k) K) (hN : N * N = 0) : (1 + N) * (1 - N) = 1 := by
  rw [add_mul, one_mul, mul_sub, mul_one, hN, sub_zero, sub_add_cancel]
end PIW.MassDataColumns
