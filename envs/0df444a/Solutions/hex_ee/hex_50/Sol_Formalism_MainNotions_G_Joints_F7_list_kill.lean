-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.F7.list_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:26:49.206191+00:00
-- url     : https://prove2.me/submissions/e4bcf146-237e-4805-815c-bd47abaf7f70

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.F7
open Formalism.MainNotions.G.Joints Formalism.MainNotions.G.GLWeightTheory
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints.F7
theorem _root_.solution (l : List (Module.End K V)) (x : V) (h : ∀ A ∈ l, A x = x ∨ A x = 0) :
    (l.prod x = x ∨ l.prod x = 0) ∧ ((∃ A ∈ l, A x = 0) → l.prod x = 0) := by
  induction l with
  | nil => exact ⟨Or.inl rfl, fun ⟨A, hA, _⟩ => absurd hA (List.not_mem_nil)⟩
  | cons A l ih =>
    obtain ⟨i1, i2⟩ := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    have hA := h A List.mem_cons_self
    rw [List.prod_cons, Module.End.mul_apply]
    refine ⟨?_, ?_⟩
    · rcases i1 with i1 | i1
      · rw [i1]; exact hA
      · rw [i1, map_zero]; exact Or.inr rfl
    · rintro ⟨B, hB, hB0⟩
      rcases List.mem_cons.1 hB with rfl | hB'
      · rcases i1 with i1 | i1
        · rw [i1]; exact hB0
        · rw [i1, map_zero]
      · rw [i2 ⟨B, hB', hB0⟩, map_zero]
end Formalism.MainNotions.G.Joints.F7
