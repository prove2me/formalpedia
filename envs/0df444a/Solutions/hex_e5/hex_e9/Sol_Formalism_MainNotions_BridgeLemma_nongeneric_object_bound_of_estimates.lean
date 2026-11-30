-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.nongeneric_object_bound_of_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:55:22.986142+00:00
-- url     : https://prove2.me/submissions/a6522d6e-bc17-44d5-bba7-0aff84d8c1e5

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_4f.hex_40.Thm_Formalism_MainNotions_BridgeLemma_gamma_factor_pos
import Theorems.hex_ac.hex_56.Thm_P2M_Formalism_MainNotions_BridgeLemma_Dstar_pos__836dca04e73c
import Theorems.hex_93.hex_33.Thm_Formalism_MainNotions_BridgeLemma_weighted_sum_bound_of_factor_estimates
import Theorems.hex_26.hex_54.Thm_Formalism_MainNotions_BridgeLemma_size_product_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_6a.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_deg_eq
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped ENNReal
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} (large₂ : SizeData₂ D) (h : UniformConstantsAndStatements.LargenessConstants) {u u' : D.what₂.Word} {Cn : ℝ} {X : TermTie D}
    (Y : LoopTie D large₂ X u u' Cn) (μsec : D.what₂.Tau → ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ)
    (hsec : ∀ τ, Formalism.QuantumDeterminants.IsSection D.R.k D.R.rS (Y.W τ).z (Y.W τ).z' (μsec τ))
    {CM Ce secondBesselConstant S gain K A Cb : ℝ} (hH : UniformConstantsAndStatements.Hyp D large₂ h) (h8 : UniformConstantsAndStatements.adm8 D large₂ h CM Ce) (h7b : UniformConstantsAndStatements.ConjugateSelfDualCharacter D secondBesselConstant)
    (O : NGObj D u u') (h1 : StepClass O S)
    (h24 : ∀ cInf constP dens, MainCount D u u' CM cInf constP dens →
      StepMean O (gain * large₂.sc.b ^ (K * (D.R.m : ℝ) ^ 4 * (D.R.f : ℝ))) (cInf * ∏' p, constP p)
        (A * ((D.R.rS : ℝ) + 1) ^ 2))
    (hB : StepB O (A * ((D.R.rS : ℝ) + 1) ^ 2) (Real.exp (Cb * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L))
      (∏ τ, MMv D u u' (Y.A τ) (μsec τ)))
    (hgain : 0 ≤ gain) (hK : 0 ≤ K) (hCB2 : 1 ≤ secondBesselConstant) (hCn : 0 ≤ Cn) (hCM : 0 ≤ CM)
    (he0 : 0 ≤ eSum D Ce) (he : eSum D Ce ≤ 1) :
    gaG D * S ≤ gain * Real.exp ((K + Cb + Real.log secondBesselConstant + 2 * Cn + CM + 1) * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) *
      ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar := by
  obtain ⟨cInf, constP, dens, a1, a2, a3, a4, a5, a6, a7⟩ := h8 hH u u'
  have hD : StandingNumericalData D h.C0 := hH.1
  have hg := gamma_factor_pos D hD.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hbpos : 0 < large₂.sc.b := by unfold Scale.b; positivity
  have hθ0 : 0 < Y.θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hbpos _) Y.θ_win.1
  have hM := a7 Y.θ hθ0 Y.W Y.goodW Y.A Y.goodS Y.deg_eq μsec hsec
  have hT : 1 ≤ Lat.Tu D u := (D.mem u).A.T_prime.one_lt.le
  have hT' : 1 ≤ Lat.Tu D u' := (D.mem u').A.T_prime.one_lt.le
  have h7 := h7b (Lat.Tu D u) (Lat.Tu D u') hT hT'
  set Q : ℝ := ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar with hQ
  have hQ0 : 0 ≤ Q := div_nonneg (by positivity) (Dstar_pos' D u).le
  rw [D.what₂.card_Tau] at hM h7
  have hrow := weighted_sum_bound_of_factor_estimates O (B4 := Y.θ ^ (2 * D.R.f) * large₂.sc.b ^ (CM * (D.R.m : ℝ) ^ 2 * (D.R.f : ℝ)) *
      ((1 + eSum D Ce) * ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar))
    (mul_nonneg hgain (Real.rpow_nonneg hbpos.le _)) (mul_pos a1 a4).le (Real.exp_pos _).le
    (pow_nonneg (by linarith) _)
    (by
      rw [mul_div_assoc]
      have : 0 ≤ large₂.sc.b ^ (CM * (D.R.m : ℝ) ^ 2 * (D.R.f : ℝ)) := Real.rpow_nonneg hbpos.le _
      positivity)
    hg.le h1 (h24 cInf constP dens ⟨a1, a2, a3, a4, a5, a6⟩) hB h7 hM
  rw [mul_div_assoc]
  refine hrow.trans ?_
  rw [mul_div_assoc (1 + eSum D Ce)]
  exact size_product_bound D large₂ hK hCB2 hCn hCM he0 he hθ0.le Y.θ_win.2 hgain hQ0
end Formalism.MainNotions.BridgeLemma
