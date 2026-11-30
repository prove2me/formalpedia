-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.sum_finrank_shifted_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:26:25.884997+00:00
-- url     : https://prove2.me/submissions/5684b033-284b-415a-acf4-8586ee6e4aca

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
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.G.Joints.KP
theorem _root_.solution (hF : FinrankHB) (K : Type) [Field K] (r : ℕ) (c : ℤ) (N : ℕ) (lo hi : Fin r → ℤ)
    (hlo : ∀ t, 0 ≤ lo t + N) (hhi : ∀ t, 0 ≤ hi t + N) (hcN : 0 ≤ c + N) :
    ∑ ka' ∈ Fintype.piFinset (fun i : Fin r => Finset.Icc (lo i) (hi i)),
        Module.finrank K (Submodule.span K (HB K r c ka')) =
      ∑ μ ∈ Fintype.piFinset (fun t : Fin r => Finset.Icc (lo t + N).toNat (hi t + N).toNat),
        sC (r + 1) (r + 1) (Fin.cons (c + N).toNat μ : Fin (r + 1) → ℕ) := by
  refine Finset.sum_bij' (fun ka' _ => fun t => (ka' t + N).toNat) (fun μ _ => fun t => (μ t : ℤ) - N)
    ?_ ?_ ?_ ?_ ?_
  · intro ka' h
    rw [Fintype.mem_piFinset] at h ⊢
    intro t
    have := h t
    rw [Finset.mem_Icc] at this ⊢
    have := hlo t
    have := hhi t
    omega
  · intro μ h
    rw [Fintype.mem_piFinset] at h ⊢
    intro t
    have := h t
    rw [Finset.mem_Icc] at this ⊢
    have := hlo t
    have := hhi t
    omega
  · intro ka' h
    rw [Fintype.mem_piFinset] at h
    funext t
    have := h t
    rw [Finset.mem_Icc] at this
    have := hlo t
    show (((ka' t + N).toNat : ℕ) : ℤ) - N = ka' t
    omega
  · intro μ h
    funext t
    show ((μ t : ℤ) - N + N).toNat = μ t
    omega
  · intro ka' h
    rw [Fintype.mem_piFinset] at h
    refine (hF K r c ka' _ N ?_ ?_).2
    · rw [Fin.cons_zero]; omega
    · intro i
      rw [Fin.cons_succ]
      have := h i
      rw [Finset.mem_Icc] at this
      have := hlo i
      omega
end Formalism.MainNotions.G.Joints.KP
