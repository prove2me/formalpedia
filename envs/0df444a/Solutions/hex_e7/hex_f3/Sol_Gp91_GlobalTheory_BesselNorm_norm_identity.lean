-- Prove2me | solution 1 for Gp91.GlobalTheory.BesselNorm.norm_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:15.729685+00:00
-- url     : https://prove2.me/submissions/5c05cab8-6bf6-42c1-8178-3fb2a0aee732

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Definitions.hex_89.hex_5b.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_WeilFormulaIntegrableComplexImports
import Definitions.hex_53.hex_ec.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapVanishingStatement
import Definitions.hex_98.hex_3f.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_GapCoefficientBoundStatement
import Definitions.hex_0d.hex_d3.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_GapCoefficientBoundDualStatement
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_08.hex_03.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapDimensionFormula
import Theorems.hex_6f.hex_86.Thm_Gp91_GlobalTheory_BesselNorm_fdegHC_pos
import Theorems.hex_e6.hex_b5.Thm_Gp91_GlobalTheory_BesselNorm_norm_integral
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_e2.hex_e8.Thm_Gp91_GlobalTheory_BesselDegree_schur_fdeg
import Theorems.hex_d1.hex_60.Thm_Gp91_GlobalTheory_rep_basic_of_isDS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.BesselNorm
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity
namespace Gp91.GlobalTheory.BesselNorm
theorem _root_.solution : HypsG → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (R : Rep k r) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (u : ℕ → ℝ) (μW μN μG νq : Measure (Formalism.QuantumDeterminants.Mt k r)), R.IsDG ε mu → Formalism.QuantumDeterminants.GapAtLeast ε mu h → GapOK k r h → SideG k r z π u μW μN μG νq → ∀ dd : ℝ, (∀ w, w ≠ 0 → PI.BesselPeriodGGP.fdegH μG R.σ w = dd) → ∀ v ∈ R.TK, ∀ ξ : Wp, (⟪ξ, be z Formalism.QuantumDeterminants.cStd π R.σ μW μN v v ξ⟫_ℂ).im = 0 ∧ 0 ≤ (⟪ξ, be z Formalism.QuantumDeterminants.cStd π R.σ μW μN v v ξ⟫_ℂ).re ∧ 0 < dd ∧ ∀ w ∈ R.sm, PI.BesselPeriodGGP.l2SG νq (fun g => be z Formalism.QuantumDeterminants.cStd π R.σ μW μN (R.σ g w) v ξ) = ENNReal.ofReal (‖w‖ ^ 2 * (⟪ξ, be z Formalism.QuantumDeterminants.cStd π R.σ μW μN v v ξ⟫_ℂ).re / dd) := by
  intro hy k r ε mu h R Wp _ _ _ _ z π u μW μN μG νq hR hgap hok hS dd hdd v hv ξ
  obtain ⟨-, -, -, -, hTK, -, hKT, ⟨w0, hw0, hw0K, -⟩, -⟩ := GlobalTheory.rep_basic_of_isDS hy.1.2.2.1 k r ε mu R hR
  obtain ⟨c, hc, hSch⟩ := GlobalTheory.BesselDegree.schur_fdeg hy k r ε μG hS.2.2.2.2.2.2.1
  obtain ⟨hdeg, hSd⟩ := hSch mu R hR
  have hw0ne : w0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hw0; exact zero_ne_one hw0
  have hd : c * Formalism.QuantumDeterminants.fdegHC mu = dd := by rw [← hdeg w0 hw0ne, hdd w0 hw0ne]
  have hpos : 0 < dd := hd ▸ mul_pos hc (fdegHC_pos mu hR.1.1.injective)
  rw [hd] at hSd
  have key := fun w hw => norm_integral hy k r ε mu h R Wp z π u μW μN μG νq hR hgap hok hS dd
    (fun a b a' b' => (hSd a b a' b').2) v hv ξ w hw
  set β := ⟪ξ, be z Formalism.QuantumDeterminants.cStd π R.σ μW μN v v ξ⟫_ℂ with hβ
  have hconj : ⟪be z Formalism.QuantumDeterminants.cStd π R.σ μW μN v v ξ, ξ⟫_ℂ = starRingEnd ℂ β := by
    rw [hβ, inner_conj_symm]
  have hre : ∀ w ∈ R.sm,
      ∫ x : Formalism.QuantumDeterminants.Mt k r, ‖be z Formalism.QuantumDeterminants.cStd π R.σ μW μN (R.σ (Matrix.of x) w) v ξ‖ ^ 2 ∂νq =
        ‖w‖ ^ 2 * β.re / dd := by
    intro w hw
    have := congrArg Complex.re (key w hw).2
    rw [hconj, ← Complex.ofReal_div, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.conj_re] at this
    rw [this]; ring
  have hw0s : w0 ∈ R.sm := hTK w0 (hKT w0 hw0K)
  refine ⟨?_, ?_, hpos, fun w hw => ?_⟩
  · have := congrArg Complex.im (key w0 hw0s).2
    rw [hconj, ← Complex.ofReal_div, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.conj_im, hw0] at this
    have h1 : (1 : ℝ) ^ 2 / dd ≠ 0 := by positivity
    have := (mul_eq_zero.1 this.symm).resolve_left h1
    linarith
  · have h1 := hre w0 hw0s
    have h2 : 0 ≤ ∫ x : Formalism.QuantumDeterminants.Mt k r,
        ‖be z Formalism.QuantumDeterminants.cStd π R.σ μW μN (R.σ (Matrix.of x) w0) v ξ‖ ^ 2 ∂νq :=
      integral_nonneg fun x => by positivity
    rw [h1, hw0, one_pow, one_mul] at h2
    by_contra hneg
    exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hneg) hpos))
  · rw [← hre w hw, ofReal_integral_eq_lintegral_ofReal (key w hw).1
      (Filter.Eventually.of_forall fun x => by positivity)]
    unfold PI.BesselPeriodGGP.l2SG
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    rfl
end Gp91.GlobalTheory.BesselNorm
