-- Prove2me | solution 1 for GlobalTheory.OnMatGram.normSq_basis_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:30:49.202115+00:00
-- url     : https://prove2.me/submissions/408adcea-f063-4d8c-9469-1d0217df44ed

import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_a7.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMinorLeOneAndHadamardColumnsStatement
import Definitions.hex_71.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylGramDeterminantLeDimPowDim
import Theorems.hex_c9.hex_ee.Thm_GlobalTheory_OnMatGram_norm_evalAt_intVec_le
import Theorems.hex_53.hex_ad.Thm_GlobalTheory_DualWeyl_coe_basis
import Theorems.hex_6d.hex_ef.Thm_GlobalTheory_DualWeyl_normSq_le_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.OnMatGram
namespace GlobalTheory.OnMatGram
theorem _root_.solution {n : ℕ} (la : Fin n → ℕ) (j : Idx la) :
    normSq la (basis la ℂ j).1 ≤ dim la := by
  refine normSq_le_dim fun g => ?_
  rw [coe_basis]
  exact norm_evalAt_intVec_le la j g
end GlobalTheory.OnMatGram
