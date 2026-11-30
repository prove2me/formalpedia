-- Prove2me | solution 1 for GlobalTheory.Mem.PerField.discr_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:51:19.83365+00:00
-- url     : https://prove2.me/submissions/4b717eab-fea1-4ff0-98f8-b6954351d8c2

import Mathlib
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_e8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmInverseHalfDifferentMulRelativeDifferent
import Theorems.hex_fa.hex_41.Thm_GlobalTheory_Mem_PerField_finrank_K
import Theorems.hex_81.hex_01.Thm_Formalism_FrobeniusOrbits_SplitK_bK_sq
import Theorems.hex_75.hex_68.Thm_Formalism_FrobeniusOrbits_SplitK_finrank_K
import Theorems.hex_c1.hex_90.Thm_GlobalTheory_discr_eq_neg_of_sq_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField GlobalTheory.Mem.Per
open scoped nonZeroDivisors Pointwise UpperHalfPlane
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PerField
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.PerField
theorem _root_.solution : NumberField.discr H.K = -(H.d : ℤ) :=
  discr_eq_neg_of_sq_eq (finrank_K H) H.hyp.2.1.squarefree
    (by have := H.hyp.2.2.2.1; omega)
    (Formalism.FrobeniusOrbits.SplitK.bK_sq (H.sqd_sq))
end GlobalTheory.Mem.PerField
