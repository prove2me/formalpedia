-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FA.Flat.log_hom_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:17:41.738413+00:00
-- url     : https://prove2.me/submissions/db34083a-55ba-41aa-a9d7-e15337e7e0f0

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_7f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBlocks
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_94.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalNeZeroOfNotMem
import Theorems.hex_45.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_blk_none_of_top
import Theorems.hex_02.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_sameOrbit_trans
import Theorems.hex_c7.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_coord_ne
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
theorem _root_.solution {M : FlagModel y Ψ N j} {n : ℕ} (BM : BaseMetric M n) {p : Ψ × Fin N} (hN : (p.2 : ℕ) + 1 = N)
    {l : Fin BM.q} {b : BM.Rb.X} (hb : b ∈ BM.O l \ bdry BM.s) {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal y)) (ho : SameOrbit (basePart M.blk z) (BM.Rb.lift b b)) :
    ∃ zb, SameOrbit zb (BM.Rb.lift b b) ∧ Real.log ((BM.hom p).h z) =
      ∑ k, (M.dy p k : ℝ) * Real.log ‖cz M (BM.F l) z k‖ + blockPot j p.2 (BM.G l p.1 b) 1 -
        Real.log ‖valAt M.x ((BM.F l).υ p) zb‖ := by
  have hc : ∀ k, cz M (BM.F l) z k ≠ 0 := by
    intro k
    unfold cz
    split_ifs with h
    · exact coord_ne BM hb.1 ho ⟨k, h⟩
    · exact one_ne_zero
  set t : K → ℂ := fun k => (cz M (BM.F l) z k)⁻¹ with ht
  have ht0 : ∀ k, t k ≠ 0 := fun k => inv_ne_zero (hc k)
  set z' : (Σ k, ι k) → ℂ := fun q => t q.1 * z q with hz'
  have hm : z' ∈ mcPts (mCoordIdeal y) :=
    mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal y) ⟨t, ht0, rfl⟩ hz
  have ho' : SameOrbit (basePart M.blk z') (BM.Rb.lift b b) := by
    refine sameOrbit_trans ⟨fun k => t k.1, fun k => ht0 _, rfl⟩ ho
  have hone : ∀ k, basePart M.blk z' ⟨k, (BM.F l).c k⟩ = 1 := by
    intro k
    have e : cz M (BM.F l) z k.1 = z ⟨k.1, (BM.F l).c k⟩ := dif_pos k.2
    show t k.1 * z ⟨k.1, (BM.F l).c k⟩ = 1
    rw [ht]
    simp only
    rw [e]
    exact inv_mul_cancel₀ (coord_ne BM hb.1 ho k)
  have h1 := (BM.induced l b hb p z' hm ho' hone 1 isBlockDiag_one (by simp)).2 (blk_none_of_top M hN)
  have h2 := (BM.hom p).smul t z ht0
  have hpos := (BM.hom p).pos z hz.1
  refine ⟨_, ho', ?_⟩
  rw [← sub_eq_zero]
  have h3 : Real.log ((BM.hom p).h z') = ∑ k, (M.dy p k : ℝ) * Real.log ‖t k‖ + Real.log ((BM.hom p).h z) := by
    show Real.log ((BM.hom p).h fun q => t q.1 * z q) = _
    rw [h2, Real.log_mul (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (ht0 k))) hpos.ne',
      Real.log_prod fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (ht0 k))]
    simp only [Real.log_zpow, BM.hom_deg]
  have h4 : ∑ k, (M.dy p k : ℝ) * Real.log ‖t k‖ = - ∑ k, (M.dy p k : ℝ) * Real.log ‖cz M (BM.F l) z k‖ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ht, norm_inv, Real.log_inv]
    ring
  rw [h3, h4] at h1
  linarith
end GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
