-- Prove2me | solution 1 for GlobalTheory.CompHt.mem_coneIdeal_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:36:11.845251+00:00
-- url     : https://prove2.me/submissions/76cc7890-50ae-4202-9d4a-55cbac5e0021

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_e8.hex_ce.Thm_GlobalTheory_CompHt_coneMap_of_isHomogeneous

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
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}
namespace GlobalTheory.CompHt
theorem _root_.solution (y : Fin N → Ω) {d : ℕ} {g : MvPolynomial (Fin N) K}
    (hg : g.IsHomogeneous d) : g ∈ coneIdeal K y ↔ aeval y g = 0 := by
  rw [coneIdeal, RingHom.mem_ker, coneMap_of_isHomogeneous y hg, (Polynomial.monic_X_pow d).mul_right_eq_zero_iff,
    Polynomial.C_eq_zero]
end GlobalTheory.CompHt
