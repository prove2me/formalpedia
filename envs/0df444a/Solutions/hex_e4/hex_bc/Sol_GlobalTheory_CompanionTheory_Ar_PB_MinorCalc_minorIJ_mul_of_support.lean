-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.MinorCalc.minorIJ_mul_of_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:22.562483+00:00
-- url     : https://prove2.me/submissions/a08740b4-21ff-4927-816a-ca62f200616a

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Theorems.hex_64.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_eq_det
import Theorems.hex_c7.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_of_card_ne
import Theorems.hex_76.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_sum_mem_eq_sum_enum
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
theorem _root_.solution (A B : Matrix (Fin N) (Fin N) R) (I C : Finset (Fin N))
    (hz : ∀ k c, c ∈ C → k ∉ C → B k c = 0) :
    minorIJ (A * B) I C = minorIJ A I C * minorIJ B C C := by
  by_cases e : I.card = C.card
  · rw [minorIJ_eq_det _ I C _ e rfl, minorIJ_eq_det A I C _ e rfl, minorIJ_eq_det B C C _ rfl rfl, ← Matrix.det_mul]
    congr 1
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    have hy : C.orderEmbOfFin rfl y ∈ C := Finset.orderEmbOfFin_mem _ _ _
    have h1 : ∑ k, A (I.orderEmbOfFin e x) k * B k (C.orderEmbOfFin rfl y) =
        ∑ k ∈ C, A (I.orderEmbOfFin e x) k * B k (C.orderEmbOfFin rfl y) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      rw [hz k _ hy hk, mul_zero]
    rw [h1, sum_mem_eq_sum_enum C]
  · rw [minorIJ_of_card_ne _ e, minorIJ_of_card_ne _ e, zero_mul]
end GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
