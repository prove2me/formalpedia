-- Prove2me | solution 1 for UpperTheory.Lit.Bur.HWSpanType.Derived.rdV_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:20.139479+00:00
-- url     : https://prove2.me/submissions/c23c20ac-0d4f-4059-ac60-1ab254df9de8

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_d6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsWtOnIffOfTorus
import Definitions.hex_0c.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SetIntegralDifferentiability
import Definitions.hex_48.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HWSpan
import Theorems.hex_2d.hex_b2.Thm_UpperTheory_Lit_Bur_HWSpanType_Derived_hasDerivAt_apply
import Theorems.hex_e9.hex_94.Thm_Formalism_REAL_exp_indefinite_unitary_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.HWSpanType UpperTheory.Lit.Bur.HWSpanType.Derived
open Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)}
namespace UpperTheory.Lit.Bur.HWSpanType.Derived
theorem _root_.solution (hs : SmoothOnGV ε π) (h1 : π 1 = 1) (hiso : ∀ g, inUJ ε g → ∀ v, ‖π g v‖ = ‖v‖)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (x y : W) :
    ⟪RdV X π 1 x, y⟫_ℂ = -⟪x, RdV X π 1 y⟫_ℂ := by
  have h := (hasDerivAt_apply hs hX x).inner ℂ (hasDerivAt_apply hs hX y)
  have hc : (fun t : ℝ => ⟪π (NormedSpace.exp ((t : ℂ) • X)) x, π (NormedSpace.exp ((t : ℂ) • X)) y⟫_ℂ)
      = fun _ => ⟪x, y⟫_ℂ := by
    funext t
    exact LinearIsometry.inner_map_map
      ⟨(π (NormedSpace.exp ((t : ℂ) • X))).toLinearMap, hiso _ (exp_indefinite_unitary_holds n ε X hX t)⟩ x y
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const (0 : ℝ) _)
  simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, h1, ContinuousLinearMap.one_apply] at h0
  linear_combination h0
end UpperTheory.Lit.Bur.HWSpanType.Derived
