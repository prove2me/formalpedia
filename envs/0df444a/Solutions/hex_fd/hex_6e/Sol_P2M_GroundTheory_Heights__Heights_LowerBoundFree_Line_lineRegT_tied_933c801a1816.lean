-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineRegT_tied_933c801a1816
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:54:30.671696+00:00
-- url     : https://prove2.me/submissions/91e0d1b9-473e-4153-908a-010134776b52

import Mathlib
import Definitions.hex_b9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Weights
import Definitions.hex_08.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineModel
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Theorems.hex_5a.hex_59.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cpReg_phReg_of_nonneg_4b3e7254526b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData BoundedPshData)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E}
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Line
theorem _root_.solution : (lineRegT II hII).IsTied where
  e1_tendsto_zero := tendsto_id.mono_left nhdsWithin_le_nhds
  K_tendsto := tendsto_inv_nhdsGT_zero
  K_ge := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    show cpReg.Clog * Real.log (Real.log t⁻¹) ≤ t⁻¹
    have : cpReg.Clog = 0 := rfl
    rw [this, zero_mul]
    exact inv_nonneg.2 (le_of_lt ht)
  compare := by
    filter_upwards [self_mem_nhdsWithin] with t ht j k x _
    have h0 : ∀ (j' : Fin (lineRegT II hII).R.N) (x' : lineModel.Xc),
        (lineRegT II hII).R.phReg (lineRegT II hII).ρ ((lineRegT II hII).K t) t j' x' = 0 :=
      fun j' x' => cpReg_phReg_of_nonneg _ (inv_nonneg.2 (le_of_lt ht)) t j' x'
    rw [h0, h0, sub_zero, abs_zero]
    exact le_of_lt ht
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
