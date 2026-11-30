-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_unique_6a8a51a71da1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:07:09.485516+00:00
-- url     : https://prove2.me/submissions/04e0af68-e920-4573-b83b-0958b1a119c0

import Mathlib
import Definitions.hex_2b.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsVerticalCartier
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Theorems.hex_e6.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_mem_mCoordIdeal_of_aeval_5b07ac38fc82
import Theorems.hex_a6.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mhAdd_fc467322316c
import Theorems.hex_5e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mhMul_fa685b51c398
import Theorems.hex_d4.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mhNeg_939cfeec3808


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
variable {κ : Type} [Fintype κ] {ι : κ → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
namespace IsValueAt
theorem _root_.solution {a : Ω} {v v' : ℂ} (hz : z ∈ mcPts (mCoordIdeal y))
    (h : IsValueAt y a z v) (h' : IsValueAt y a z v') : v = v' := by
  obtain ⟨d, g, h1, hg, hh, hy, hyg, hz1, hzg⟩ := h
  obtain ⟨d', g', h1', hg', hh', hy', hyg', hz1', hzg'⟩ := h'
  have hm : IsMultiHomog (g * h1' - g' * h1) (d + d') := by
    rw [sub_eq_add_neg]
    refine ProjLine.mhAdd (ProjLine.mhMul hg hh') (ProjLine.mhNeg ?_)
    rw [add_comm]
    exact ProjLine.mhMul hg' hh
  have h0 : aeval y (g * h1' - g' * h1) = 0 := by
    rw [map_sub, map_mul, map_mul, hyg, hyg']
    ring
  have hz0 := hz.2 _ (mem_mCoordIdeal_of_aeval hm h0)
  rw [map_sub, map_mul, map_mul, eval_sub, eval_mul, eval_mul, hzg, hzg', sub_eq_zero] at hz0
  have hne : eval z (map (Int.castRingHom ℂ) h1) * eval z (map (Int.castRingHom ℂ) h1') ≠ 0 :=
    mul_ne_zero hz1 hz1'
  apply mul_right_cancel₀ hne
  linear_combination hz0
end IsValueAt
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
