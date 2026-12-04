-- Prove2me | solution 1 for GlobalTheory.CompHt.aeval_eq_zero_of_mem_coneIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:30.78035+00:00
-- url     : https://prove2.me/submissions/058002a0-3713-44fa-9bd3-0ad9594bb468

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_7f.hex_18.Thm_GlobalTheory_CompHt_mem_coneIdeal_iff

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
theorem _root_.solution {y : Fin N → Ω} {g : MvPolynomial (Fin N) K} (hg : g ∈ coneIdeal K y) :
    aeval y g = 0 := by
  rw [← g.sum_homogeneousComponent, map_sum]
  exact Finset.sum_eq_zero fun d _ => (mem_coneIdeal_iff y g).1 hg d
end GlobalTheory.CompHt
