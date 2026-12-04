-- Prove2me | solution 1 for Formalism.L2.Ker.brOne_member
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:20:04.314979+00:00
-- url     : https://prove2.me/submissions/4c03dc42-1199-40b2-a590-c6749ef4e585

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
import Theorems.hex_9d.hex_7f.Thm_Formalism_L2_Ker_sameShiftTr
import Theorems.hex_f2.hex_06.Thm_Formalism_L2_Ker_brOne_mem
import Theorems.hex_5a.hex_03.Thm_Formalism_L2_Ker_brOne_xi_ne
import Theorems.hex_db.hex_0e.Thm_Formalism_L2_Ker_interlace_iff
import Theorems.hex_6d.hex_88.Thm_Formalism_L2_Col_nablaSq_eq_delSq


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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open Formalism.MainNotions.product_first_zeroth_parts
namespace Formalism.L2.Ker
theorem _root_.solution (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) (τ : D.what₂.Tau)
    (hI : Formalism.MainNotions.PrimeDegreeVariant.Interlace (Nm_succ D.R) (lamTr D u τ) (sgTr D u τ)) :
    (∀ f, brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) f ∈ delSq ℂ _ (sgTr D u τ)) ∧
      ∃ f ∈ delSq ℂ _ (lamTr D u τ), brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) f ≠ 0 := by
  have hI' := (interlace_iff _ _ (Nm_succ D.R)).1 hI
  have hS := sameShiftTr D u τ hI
  refine ⟨fun f => ?_, xiBr ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ), ?_, brOne_xi_ne _ _ _ hI' hS⟩
  · rw [← nablaSq_eq_delSq]; exact brOne_mem _ _ _ f
  · rw [← nablaSq_eq_delSq]; exact xiBr_mem _ _ _ hI' hS
end Formalism.L2.Ker
