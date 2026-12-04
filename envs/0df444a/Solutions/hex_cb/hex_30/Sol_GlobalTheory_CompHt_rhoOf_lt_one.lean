-- Prove2me | solution 1 for GlobalTheory.CompHt.rhoOf_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:37:52.117511+00:00
-- url     : https://prove2.me/submissions/71d3e8cb-c388-4547-b6f5-ef7a4ab6ab7f

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_f6.hex_ef.Thm_GlobalTheory_CompHt_vdm_pos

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
theorem _root_.solution {u' u : ι → Fin N → ℤ} (h' : ∀ τ, StrictAnti (u' τ)) (h : ∀ τ, StrictAnti (u τ)) :
    rhoOf u' u < 1 :=
  sub_lt_self _ (div_pos (Int.cast_pos.2 (vdm_pos h')) (Int.cast_pos.2 (vdm_pos h)))
end GlobalTheory.CompHt
