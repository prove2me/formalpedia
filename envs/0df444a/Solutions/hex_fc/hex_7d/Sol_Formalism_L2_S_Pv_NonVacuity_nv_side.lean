-- Prove2me | solution 1 for Formalism.L2.S.Pv.NonVacuity.nv_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:39:06.154508+00:00
-- url     : https://prove2.me/submissions/6ae2551e-36ac-4af3-b510-89a7b5447336

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
import Definitions.hex_3b.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HzOfInWb
import Theorems.hex_f0.hex_d1.Thm_Formalism_L2_S_Pv_NonVacuity_hz_of_inWb
import Theorems.hex_1d.hex_6c.Thm_Formalism_L2_SG_LitS_PfNVG_besselNVG
import Theorems.hex_69.hex_63.Thm_Formalism_L2_S_Pv_Mom_psiGen_const
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_ad.hex_ec.Thm_Formalism_MainNotions_epsilon_signature_eq
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k
import Theorems.hex_09.hex_8b.Thm_Formalism_MainNotions_lambda_highest_weight_eq
import Theorems.hex_35.hex_d4.Thm_Formalism_MainNotions_numeric_setting_of_datum
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.NonVacuity
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S
variable [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG]
namespace Formalism.L2.S.Pv.NonVacuity
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT : ℝ} (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (hCl : 1 ≤ Cl) (τ : D.what₂.Tau) (u : D.what₂.Word) {z : Fin (2 * D.R.rS + D.R.k + 1) → ℂ}
    (hz : inWb D.R.k D.R.rS z) (hT : 0 < Tz D.R.k D.R.rS z) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : MatKR D.R.k D.R.rS → (H →L[ℂ] H)}
    (hσ : IsDSHpk D.R.k D.R.rS (epsSH D.R) (lamD D τ) σ) {Vp : Type} [NormedAddCommGroup Vp]
    [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp] {π : MatKR D.R.k D.R.rS → (Vp →L[ℂ] Vp)}
    (hπ : IsColsType D u τ z π) {w0 : H} (hw0 : IsLowUnitH D.R.k D.R.rS (epsSH D.R) (lamD D τ) σ w0)
    {μW μN : Measure (Mt D.R.k D.R.rS)} (hW : IsHaarOn (UWset D.R.k D.R.rS z) μW)
    (hN : IsHaarOn (Nset D.R.k D.R.rS) μN) :
    ∃ x ∈ Formalism.FourierDecayAlt.ThreeDimData.DDsp σ w0, ∃ y ∈ Formalism.FourierDecayAlt.ThreeDimData.DDsp σ w0,
      Formalism.FourierDecayAlt.ThreeDimData.be z (((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ)) π σ μW μN x y ≠ 0 := by
  obtain ⟨⟨hk1, hkev, -, -, hc, huHC, hlHC, hint, hhalf, hgb⟩, -⟩ :=
    numeric_setting_of_datum D large₂ C' Cl Cg cb Cu cT CT 1 hH hCl hCl τ u z (hz_of_inWb hz) hT
  have hk2 : 2 ≤ D.R.k := by have := Formalism.MainNotions.BridgeLemma.five_le_k D; omega
  have hσ' : IsDSHpk D.R.k D.R.rS (CayleySignature.eps48 D.R.k D.R.rS) (CayleySignature.lam48 D.R.k D.R.rS (v48 D τ) (b48 D τ)) σ := by
    rw [epsilon_signature_eq, lambda_highest_weight_eq]; exact hσ
  have hw0' : IsLowUnitH D.R.k D.R.rS (CayleySignature.eps48 D.R.k D.R.rS) (CayleySignature.lam48 D.R.k D.R.rS (v48 D τ) (b48 D τ)) σ w0 := by
    rw [epsilon_signature_eq, lambda_highest_weight_eq]; exact hw0
  obtain ⟨x, x₀, hx, hx₀, hne⟩ := Formalism.L2.SG.LitS.PfNVG.besselNVG D.R.k D.R.rS z _ (uS D u τ) (v48 D τ) (b48 D τ)
    hk2 hkev hz hT hc huHC hlHC hint hhalf hgb H σ hσ' Vp π hπ w0 hw0' μW μN hW hN
  refine ⟨σ x w0, Submodule.subset_span ⟨x, hx, rfl⟩, σ x₀ w0, Submodule.subset_span ⟨x₀, hx₀, rfl⟩, ?_⟩
  unfold Formalism.FourierDecayAlt.ThreeDimData.be Formalism.FourierDecayAlt.ThreeDimData.beInt
  rw [← Formalism.L2.S.Pv.Mom.psiGen_const]
  exact hne
end Formalism.L2.S.Pv.NonVacuity
