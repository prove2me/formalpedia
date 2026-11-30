-- Prove2me | solution 1 for CompanionTheory.D.Upq.Sm.intertwiner_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:11:11.95386+00:00
-- url     : https://prove2.me/submissions/cebbc726-4c48-4d03-9837-801da7ae70aa

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_54.hex_a4.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SigmaFiniteQuotients_Exists
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_67.hex_a1.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_ParametricIntegralSmoothness_IntCommute
import Theorems.hex_a3.hex_5c.Thm_CompanionTheory_D_Upq_Sm_map_integral_of_bound
import Theorems.hex_89.hex_90.Thm_CompanionTheory_D_Upq_Sm_isSm_integral
import Theorems.hex_90.hex_64.Thm_CompanionTheory_D_Upq_ModEx_MG_measurableEmbedding_toM
import Theorems.hex_9b.hex_cf.Thm_CompanionTheory_D_Upq_Quot_IsHaarOnM_lt_top_of_isCompact
import Theorems.hex_7f.hex_13.Thm_CompanionTheory_D_Upq_Quot_map_comap_toM
import Theorems.hex_a3.hex_7a.Thm_CompanionTheory_D_Upq_Sm_ex_mem_of_lie
import Theorems.hex_b0.hex_c1.Thm_CompanionTheory_D_Upq_Sm_repOn_of_conj
import Theorems.hex_63.hex_22.Thm_P2M_CompanionTheory_D_Upq_Sm_dsigW_eq__320e841fce93
import Theorems.hex_94.hex_8b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_hermitian_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold Convolution
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Sm
open PI CompanionTheory.D.Upq.ModEx
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {G : Set (Mat n)} {σ : Mat n → (H →L[ℂ] H)} {hG : IsMatGroup G}
open PI.UpqRep
namespace CompanionTheory.D.Upq.Sm
theorem _root_.solution : Formalism.FourierDecayAlt.ThreeDimData.IntCommute := by
  intro k r ε lam H _ _ _ σ Wp _ _ _ _ μG B _ hσ hμ hadd hsmul ⟨C, Ws, hWs, hB⟩ x hx f hf hc
  obtain ⟨P, ⟨⟨hP, hPJ⟩, -⟩, -, -, ⟨⟨h1, hm⟩, -, -⟩, -⟩ := hσ
  have hG : PI.IsMatGroup (UH (Hpk k r)) := PI.QuotSetU.UnitaryGroupMassFormula.unitary_hermitian_group k r
  have h : RepOn (UH (Hpk k r)) σ := repOn_of_conj hP hPJ h1 hm
  have hy := isSm_integral hG h hx hμ hf hc
  refine ⟨hy, ?_⟩
  have hι := MG.measurableEmbedding_toM (hG := hG)
  have hmap := Quot.map_comap_toM hG (μ := μG) hμ.2.2.1
  set μ' := μG.comap (MG.toM (hG := hG)) with hμ'
  haveI : IsFiniteMeasureOnCompacts μ' := ⟨fun K hK => by
    rw [hμ', hι.comap_apply]
    exact Quot.IsHaarOnM.lt_top_of_isCompact hG hμ (hK.image (MG.continuous_mat (hG := hG)))⟩
  rw [← hmap, hι.integral_map] at hy ⊢
  rw [hι.integral_map]
  refine map_integral_of_bound (hG := hG) (φ := fun g => f g.toM) h hx
    (hf.comp MG.continuous_mat) (hc.comp_isClosedEmbedding MG.isClosedEmbedding_mat) hy hadd hsmul
    (ι := Fin Ws.length) (W := Ws.get)
    (fun i X hX t => ex_mem_of_lie (hWs _ (List.get_mem _ _) X hX) t) (C := C) fun y hy => ?_
  refine (hB y hy).trans_eq ?_
  congr 1
  simp only [dsigW_eq', List.get_eq_getElem]
  exact (Fin.sum_univ_fun_getElem Ws fun W => ‖dsW σ W y‖).symm
end CompanionTheory.D.Upq.Sm
