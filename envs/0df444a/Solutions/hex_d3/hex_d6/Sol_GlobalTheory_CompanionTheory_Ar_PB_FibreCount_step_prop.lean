-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibreCount.step_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:36:32.772395+00:00
-- url     : https://prove2.me/submissions/68529d45-eb77-426f-867b-b1f04648051d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_1e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirstStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Theorems.hex_e8.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_minor_off_step
import Theorems.hex_65.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_minors_of_mul
import Theorems.hex_b3.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_plucker_inj
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibreCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
namespace GlobalTheory.CompanionTheory.Ar.PB.FibreCount
theorem _root_.solution {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} {F : FrameData ι Ψ N M.Ω M.blk}
    (hF : M.IsFrame F) {β : (Σ k, baseIdx ι M.blk k) → ℂ} (hβ : β ∈ mcPts (mCoordIdeal M.x))
    (hgβ : M.GoodAt F (mCoordIdeal β)) {p : Ψ × Fin N} {k : K} (hk : M.blk p = some k)
    (hpr : IsProperStep N j p.2) {T h₁ h₂ : Matrix (Fin N) (Fin N) ℂ} (hT : IsBlockDiag j T ∧ T.det ≠ 0)
    (b₁ : IsBlockDiag j h₁) (b₂ : IsBlockDiag j h₂) {c e₁ e₂ : ℂ} (he₁ : e₁ ≠ 0)
    (hm : ∀ m : ι k, e₁ * ∑ I, valAt M.x (F.u ⟨k, m⟩ I) β * minorIJ (T * h₁) I (stepCols N j p.2) =
      c * (e₂ * ∑ I, valAt M.x (F.u ⟨k, m⟩ I) β * minorIJ (T * h₂) I (stepCols N j p.2))) (I : Finset (Fin N)) :
    minorIJ h₁ I (stepCols N j p.2) = (c * e₂ / e₁) * minorIJ h₂ I (stepCols N j p.2) := by
  refine minors_of_mul M.j_le p.2 hT.2 (fun I => ?_) I
  have := plucker_inj M hF hβ hgβ hk
    (fun I => e₁ * minorIJ (T * h₁) I (stepCols N j p.2) - c * e₂ * minorIJ (T * h₂) I (stepCols N j p.2))
    (fun I hI => by
      rw [minor_off_step M.j_le hpr (hT.1.mul b₁) hI, minor_off_step M.j_le hpr (hT.1.mul b₂) hI]
      ring)
    (fun m => by
      simp only [mul_sub, Finset.sum_sub_distrib]
      have g1 : ∀ (a : ℂ) (A : Matrix (Fin N) (Fin N) ℂ),
          ∑ I, valAt M.x (F.u ⟨k, m⟩ I) β * (a * minorIJ A I (stepCols N j p.2)) =
            a * ∑ I, valAt M.x (F.u ⟨k, m⟩ I) β * minorIJ A I (stepCols N j p.2) := fun a A => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [g1, g1, hm m]
      ring) I
  beta_reduce at this
  field_simp
  linear_combination this
end GlobalTheory.CompanionTheory.Ar.PB.FibreCount
