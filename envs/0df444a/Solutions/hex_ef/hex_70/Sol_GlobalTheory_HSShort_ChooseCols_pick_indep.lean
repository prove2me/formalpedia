-- Prove2me | solution 1 for GlobalTheory.HSShort.ChooseCols.pick_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:07:17.547741+00:00
-- url     : https://prove2.me/submissions/46444d2a-7974-4659-9c20-cb739e91938b

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_bb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMultiplicationFlatColumnsEvalStatement
import Definitions.hex_25.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentOfFiltrationSymbolDetNeZeroStatement
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymbolsOfEvaluatedColumnsHermitianMultSystemStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDeepestFiltrationStepEqRationalStatement
import Definitions.hex_73.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockWordOfTypeProdStatement
import Definitions.hex_99.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExchangeIndependentCompletionStatement
import Definitions.hex_86.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisChoiceDetNeZeroStatement
import Definitions.hex_b0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockSymbolMatrixNeZeroStatement
import Definitions.hex_f4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetColumnsNeZeroOfPointValuesIndependentStatement
import Definitions.hex_5e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShortColumnsDetNeZeroHilbertSamuel
import Theorems.hex_82.hex_d7.Thm_GlobalTheory_ExactSeq_finite_of_isNoetherian
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.ChooseCols
namespace GlobalTheory.HSShort.ChooseCols
theorem _root_.solution : ∀ (E M X : Type) [Field E] [AddCommGroup M] [Module E M] (g : X → M) (U : Submodule E M),
    Submodule.span E (Set.range g) = U → FiniteDimensional E U →
    ∃ (n : ℕ) (σ : Fin n → X), n = Module.finrank E U ∧ LinearIndependent E fun k => g (σ k) := by
  intro E M X _ _ _ g U hU hfin
  classical
  obtain ⟨B, hBsub, hBspan, hBind⟩ := exists_linearIndependent E (Set.range g)
  rw [hU] at hBspan
  have hBU : ∀ x ∈ B, x ∈ U := fun x hx => hBspan ▸ Submodule.subset_span hx
  have hind' : LinearIndependent E (fun x : B => (⟨x.1, hBU x.1 x.2⟩ : U)) :=
    LinearIndependent.of_comp U.subtype hBind
  haveI : Finite B := hind'.finite_of_isNoetherian
  haveI : Fintype B := Fintype.ofFinite B
  have hsrc : ∀ x : B, ∃ y, g y = x.1 := fun x => hBsub x.2
  choose τ hτ using hsrc
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  refine ⟨Fintype.card B, fun k => τ (e k), ?_, ?_⟩
  · rw [← hBspan]
    have h := finrank_span_eq_card hBind
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq] at h
    exact h.symm
  · have h := hBind.comp e e.injective
    convert h using 1
    funext k
    exact hτ (e k)
end GlobalTheory.HSShort.ChooseCols
