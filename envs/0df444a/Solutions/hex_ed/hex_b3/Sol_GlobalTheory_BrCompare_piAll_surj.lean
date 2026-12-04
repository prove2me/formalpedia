-- Prove2me | solution 1 for GlobalTheory.BrCompare.piAll_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:04:47.850615+00:00
-- url     : https://prove2.me/submissions/e6e8709e-f790-4c5d-abcd-bd94224d7e46

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeOfHighestVectorRowOperatorStableStatement
import Definitions.hex_9f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastRowTopComponentDualWeylEqMonomialMulStatement
import Definitions.hex_f2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsInDualWeylModuleStatement
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacingStatement
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusionStatement
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficientStatement
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProductStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d2.hex_66.Thm_GlobalTheory_OrbitSpan_prod_mem_span_prod
import Theorems.hex_be.hex_70.Thm_GlobalTheory_T_dual_weyl_spanned_by_interlacing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
open GlobalTheory GlobalTheory.BrCompare
open GlobalTheory.IndefiniteRowSideFullHecke Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.BranchFormula
open scoped Pointwise
variable {K : Type} [Field K] [CharZero K] {n : ℕ} {ι : Type} [Fintype ι]
  {lam : ι → DomWeight (n + 1)} {sg : ι → DomWeight n}
namespace GlobalTheory.BrCompare
theorem _root_.solution (hI : ∀ τ, InterlacingNumerators.Interlace (lam τ) (sg τ)) (hE : ∀ τ, InterlacingNumerators.EqualLast (lam τ) (sg τ)) :
    VV K sg ≤ LinearMap.range (InterlacingNumerators.piAll K lam sg) := by
  classical
  rw [InterlacingNumerators.piAll, Finsupp.range_linearCombination]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, rfl⟩
  have h := GlobalTheory.OrbitSpan.prod_mem_span_prod (K := K) Finset.univ
    (fun τ => Set.range fun g => blockEmb K τ (InterlacingNumerators.piGen K (lam τ) (sg τ) g)) (fun τ => blockEmb K τ (f τ)) fun τ => by
      have h1 := Submodule.mem_map_of_mem (f := (blockEmb K τ).toLinearMap) (GlobalTheory.T.dual_weyl_spanned_by_interlacing K n _ _ (hI τ) (hE τ) (hf τ))
      rw [Submodule.map_span, ← Set.range_comp] at h1
      exact h1
  refine Submodule.span_mono ?_ h
  intro y hy
  obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_prod _ _).1 hy
  choose g' hg' using hg
  exact ⟨g', Finset.prod_congr rfl fun τ _ => hg' τ⟩
end GlobalTheory.BrCompare
