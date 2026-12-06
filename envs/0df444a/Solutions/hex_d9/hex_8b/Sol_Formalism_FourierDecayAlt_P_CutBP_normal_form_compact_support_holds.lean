-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.normal_form_compact_support_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:22:44.562769+00:00
-- url     : https://prove2.me/submissions/29f04b55-fc1d-41ac-b3b0-b37906f3d425

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d6.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopC
import Definitions.hex_02.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowFibre
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
import Theorems.hex_a7.hex_27.Thm_Formalism_FourierDecayAlt_P_CutBP_EE_top_nonneg
import Theorems.hex_fc.hex_c9.Thm_Formalism_FourierDecayAlt_P_CutBP_iter_levels
import Theorems.hex_38.hex_f0.Thm_Formalism_FourierDecayAlt_P_CutBP_normC_one
import Theorems.hex_ff.hex_a5.Thm_Formalism_FourierDecayAlt_P_TBBx3_ew_zero_nil
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem solution : NFFormCpt := by
  intro hA Wp Wq _ _ _ _ _ _ P p X Y w Cb hCb hX hw hmeas
  obtain ⟨-, -, h0⟩ := iter_levels hA p X Y w Cb hCb hX hw hmeas (P.r + 1) 0 (by omega)
  have hc0 : ∀ c : Fin 0 → ℂ, EE p X w 0 c = (p.RR X 0 w [] []).re := by
    intro c
    unfold EE ptJ
    rw [List.ofFn_zero, TBBx3.ew_zero_nil, normC_one, div_one]
  have hvol : (volume : Measure (Fin 0 → ℂ)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp
  simp_rw [hc0] at h0
  rw [lintegral_const, hvol, mul_one] at h0
  have hnn : 0 ≤ᵐ[volume] topD p X w := Filter.Eventually.of_forall fun c => EE_top_nonneg p X w c
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, ← h0]
  have hpos : 0 ≤ (p.RR X 0 w [] []).re := by
    have := (iter_levels hA p X Y w Cb hCb hX hw hmeas (P.r + 1) 0 (by omega)).1 Fin.elim0
      (fun l => l.elim0)
    rwa [hc0] at this
  rw [ENNReal.toReal_ofReal hpos]
