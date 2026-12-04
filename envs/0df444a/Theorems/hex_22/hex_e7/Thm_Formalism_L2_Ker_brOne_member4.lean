-- Prove2me | Theorems.hex_22.hex_e7.Thm_Formalism_L2_Ker_brOne_member4
-- name    : Formalism.L2.Ker.brOne_member4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:29:31.118092+00:00
-- url     : https://prove2.me/theorems/22e777c4-0cfa-5e26-b676-aae7f33e4183
-- title:
--   Ker: br One member4
-- statement:
--   The Ker construction uses the br One member4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/InterlaceDifferenceShiftInvariant.lean#L3317-L3331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/InterlaceDifferenceShiftInvariant.lean#L3317-L3331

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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open Formalism.MainNotions.product_first_zeroth_parts

theorem Formalism.L2.Ker.brOne_member4 (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) (τ : D.what₂.Tau)
    (hI : Formalism.MainNotions.PrimeDegreeVariant.Interlace (Nm_succ D.R) (lamTr D u τ) (sgTr D u τ)) :
    (∀ f ∈ delSq ℂ _ (lamTr D u τ), brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) f ∈ delSq ℂ _ (sgTr D u τ)) ∧
    (∃ f ∈ delSq ℂ _ (lamTr D u τ), brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) f ≠ 0) ∧
    (∀ (g : GL (Fin (D.R.N D.R.m - 1)) ℂ), ∀ f ∈ delSq ℂ _ (lamTr D u τ),
      brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ)
          (sqAct ℂ _ (lamTr D u τ) (Formalism.MainNotions.PrimeDegreeVariant.embGL ℂ _ _ (Nm_succ D.R) g) f) =
        sqAct ℂ _ (sgTr D u τ) g (brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) f)) ∧
    (∀ (a : ℂˣ), ∀ f ∈ delSq ℂ _ (lamTr D u τ),
      brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) (sqAct ℂ _ (lamTr D u τ) (Formalism.MainNotions.PrimeDegreeVariant.lastGL ℂ _ a) f) =
        ((a ^ Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ) : ℂˣ) : ℂ) •
          brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) f) := by sorry
