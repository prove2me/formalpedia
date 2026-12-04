-- Prove2me | solution 1 for GlobalTheory.CompHt.isHomogeneous_coneIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:20:51.532484+00:00
-- url     : https://prove2.me/submissions/398f5978-73dc-465b-8149-0e4b8dcf8095

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_cf.hex_66.Thm_GlobalTheory_CompHt_mem_coneIdeal_of_isHomogeneous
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
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompHt
theorem _root_.solution (y : Fin N → Ω) :
    (coneIdeal K y).IsHomogeneous (homogeneousSubmodule (Fin N) K) := fun d g hg => by
  have e : ((DirectSum.decompose (homogeneousSubmodule (Fin N) K) g d : _) : MvPolynomial (Fin N) K) =
      homogeneousComponent d g := MvPolynomial.decomposition.decompose'_apply g d
  rw [e, mem_coneIdeal_of_isHomogeneous y (homogeneousComponent_isHomogeneous d g)]
  exact (mem_coneIdeal_iff y g).1 hg d
end GlobalTheory.CompHt
