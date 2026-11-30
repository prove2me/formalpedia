-- Prove2me | solution 1 for Formalism.MainNotions.LocalBesselAndTopKernel.NV_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:38:02.25413+00:00
-- url     : https://prove2.me/submissions/8749f304-6170-4683-a0ad-50d09a52f98e

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Theorems.hex_09.hex_8b.Thm_Formalism_MainNotions_lambda_highest_weight_eq
import Theorems.hex_ad.hex_ec.Thm_Formalism_MainNotions_epsilon_signature_eq
import Theorems.hex_ba.hex_dd.Thm_Formalism_MainNotions_psiS_eq
import Theorems.hex_35.hex_d4.Thm_Formalism_MainNotions_numeric_setting_of_datum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions
namespace LocalBesselAndTopKernel
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C0 C' Cl Cg cb Cu cT CT C : ℝ)
    (hy : LocalBesselAndTopKernel.hyp D large₂ C0 C' Cl Cg cb Cu cT CT) (hCl : 1 ≤ Cl) (hC : C ≤ Cl) (h : CayleySignature.Conclusion2 D C)
    (τ : D.what₂.Tau) (u : D.what₂.Word) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ → (H →L[ℂ] H))
    (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    (π : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ → (Wp →L[ℂ] Wp))
    (z : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (w : H)
    (μG μS ν : MeasureTheory.Measure (Formalism.QuantumDeterminants.Mt D.R.k D.R.rS))
    (hσ : IsRowsDS D τ σ) (hπ : IsColsType D u τ z π)
    (hz : ∀ a : Fin D.R.rS, z (Formalism.QuantumDeterminants.eI D.R.k D.R.rS a) = 0 ∧ z (Formalism.QuantumDeterminants.esI D.R.k D.R.rS a) = 0)
    (hT : 0 < Formalism.QuantumDeterminants.Tz D.R.k D.R.rS z)
    (hw : IsLowUnitH D.R.k D.R.rS (epsSH D.R) (lamSH D.R (D.hc τ)) σ w)
    (hG : IsHaarOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)) μG)
    (hS : IsHaarOn (Formalism.QuantumDeterminants.Sset D.R.k D.R.rS z) μS) (hQ : IsQuotMeas μG μS ν) :
    ∃ W : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ → Wp,
      MeasureTheory.AEStronglyMeasurable (fun x => W (Matrix.of x)) μG ∧
      MeasureTheory.AEStronglyMeasurable (fun x => W (Matrix.of x)) ν ∧
      IsSPsiEquiv (k := D.R.k) (r := D.R.rS) z (psiS D z) π W ∧ l2SG ν W < ⊤ ∧ l2SG ν W ≠ 0 ∧
      ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS), rconv μG (eFun μG σ w) W x = W x := by
  obtain ⟨hSet, hGap⟩ := numeric_setting_of_datum D large₂ C' Cl Cg cb Cu cT CT C hy.2.1 hCl hC τ u z hz hT
  have hc : CompleteSpace H := by
    obtain ⟨P, _, hDS⟩ := hσ
    exact hDS.1
  have hf : FiniteDimensional ℂ Wp := by
    obtain ⟨g, _, hU⟩ := hπ
    exact hU.2.1
  have hσ' : IsDSHpk D.R.k D.R.rS (CayleySignature.eps48 D.R.k D.R.rS) (CayleySignature.lam48 D.R.k D.R.rS (v48 D τ) (b48 D τ)) σ := by
    rw [lambda_highest_weight_eq, epsilon_signature_eq]; exact hσ
  have hw' : IsLowUnitH D.R.k D.R.rS (CayleySignature.eps48 D.R.k D.R.rS) (CayleySignature.lam48 D.R.k D.R.rS (v48 D τ) (b48 D τ)) σ w := by
    rw [lambda_highest_weight_eq, epsilon_signature_eq]; exact hw
  have := h D.R.k D.R.rS z _ (uS D u τ) (v48 D τ) (b48 D τ) hSet hGap H σ hσ' Wp π hπ w hw' μG μS ν hG hS hQ
  rw [psiS_eq]
  exact this
end LocalBesselAndTopKernel
end Formalism.MainNotions
