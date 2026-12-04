-- Prove2me | solution 1 for GlobalTheory.CompHt.one_sub_rhoOf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:57:54.384912+00:00
-- url     : https://prove2.me/submissions/71b1194c-a5fa-44c3-926e-1977e57c4cd4

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.CompHt
theorem _root_.solution {u' u : ι → Fin N → ℤ} (h : vdm u ≠ 0) :
    (1 - rhoOf u' u) * (vdm u : ℤ) = (vdm u' : ℤ) := by
  rw [rhoOf, sub_sub_cancel, div_mul_cancel₀ _ (Int.cast_ne_zero.2 h)]
end GlobalTheory.CompHt
