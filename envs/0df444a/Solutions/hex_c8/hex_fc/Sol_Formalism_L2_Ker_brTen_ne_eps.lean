-- Prove2me | solution 1 for Formalism.L2.Ker.brTen_ne_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:26:32.955184+00:00
-- url     : https://prove2.me/submissions/664818c9-f915-42b7-bf1f-d14dc1c2001b

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_f4.hex_f1.Thm_Formalism_L2_Ker_brTen_ne
import Theorems.hex_34.hex_8d.Thm_Formalism_L2_Ker_negOp_mem
import Theorems.hex_b6.hex_39.Thm_Formalism_L2_Ker_negOp_negOp
import Theorems.hex_78.hex_f1.Thm_Formalism_L2_Ker_sgnSg_mul_self
import Theorems.hex_e1.hex_ab.Thm_Formalism_L2_Ker_brTen_negOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}
namespace Formalism.L2.Ker
theorem _root_.solution (hI : (D.fm u).SgInterlace) :
    ∃ q ∈ CSpan ((D.fm u).lam D.R.m), negOp D u q = sgnSg D u • q ∧ brTen D u q ≠ 0 := by
  obtain ⟨p, hp, hne⟩ := brTen_ne (D := D) (u := u) hI
  have hs := sgnSg_mul_self (D := D) (u := u)
  refine ⟨(1 / 2 : ℂ) • (p + sgnSg D u • negOp D u p),
    Submodule.smul_mem _ _ (add_mem hp (Submodule.smul_mem _ _ (negOp_mem hp))), ?_, ?_⟩
  · have e1 : negOp D u ((1 / 2 : ℂ) • (p + sgnSg D u • negOp D u p)) = (1 / 2 : ℂ) • (negOp D u p + sgnSg D u • p) := by
      rw [map_smul, map_add, map_smul, negOp_negOp]
    have e2 : sgnSg D u • ((1 / 2 : ℂ) • (p + sgnSg D u • negOp D u p)) = (1 / 2 : ℂ) • (negOp D u p + sgnSg D u • p) := by
      rw [smul_comm, smul_add, smul_smul, hs, one_smul, add_comm]
    rw [e1, e2]
  · rw [map_smul, map_add, map_smul, brTen_negOp hI hp, smul_smul, hs, one_smul, ← two_smul ℂ, smul_smul]
    norm_num
    exact hne
end Formalism.L2.Ker
