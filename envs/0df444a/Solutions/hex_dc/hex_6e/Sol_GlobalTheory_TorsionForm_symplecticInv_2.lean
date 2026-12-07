-- Prove2me | solution 2 for GlobalTheory.TorsionForm.symplecticInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:46:46.239049+00:00
-- url     : https://prove2.me/submissions/47ae8d71-361e-4ff8-9d87-95dd5748107f

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_69.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransformStatement
import Definitions.hex_36.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimageStatement
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEqStatement
import Definitions.hex_81.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariantStatement
import Definitions.hex_b2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChangeStatement
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInv
import Theorems.hex_dc.hex_d7.Thm_GlobalTheory_T_fiber_conjugation_strip_invariant
import Theorems.hex_39.hex_00.Thm_GlobalTheory_T_fundamental_domain_symplectic_preimage
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_T_integral_symplectic_preimage_eq
import Theorems.hex_d3.hex_81.Thm_GlobalTheory_T_period_datum_curvature_integral_change
import Theorems.hex_9a.hex_72.Thm_GlobalTheory_T_period_map_moebius_denom_unit
import Theorems.hex_c2.hex_a8.Thm_GlobalTheory_T_period_vector_moebius_transform


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution : SymplecticInv := by
  unfold SymplecticInv
  intro E _ _ _ g n B τ M γ j h hτ hD β b hb T hT
  obtain ⟨F, hH, hM⟩ := hT
  obtain ⟨D₁, hD₁, hK⟩ := hH
  have hu : IsUnit (den γ (τ b)) := GlobalTheory.T.period_map_moebius_denom_unit B τ γ hD.1 b hb
  refine ⟨F, ⟨_, GlobalTheory.T.fundamental_domain_symplectic_preimage M γ D₁ hD₁, fun u hu' => ?_⟩, hM⟩
  obtain ⟨K, hKK, hF⟩ := hK u hu'
  refine ⟨kerConj n (den γ (τ b)) K, GlobalTheory.T.period_datum_curvature_integral_change B τ M γ j h β b u D₁ K hτ hD hb hKK, ?_⟩
  rw [hF]
  refine congrArg phi ?_
  rw [← GlobalTheory.T.integral_symplectic_preimage_eq γ D₁]
  refine congrArg (fun f : Fl g → Ext (n + n) => ∫ x in (fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D₁, f x)
    (funext fun x => ?_)
  have hc : (den γ (τ b))ᴴ * ((den γ (τ b))⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
      Matrix.conjTranspose_one]
  show _ = strN (m := n + n) (kerConj n (den γ (τ b)) K 1 (per (τ b) x) (per (τ b) x))
  rw [kerConj, GlobalTheory.T.period_vector_moebius_transform γ (τ b) x hu]
  exact (GlobalTheory.T.fiber_conjugation_strip_invariant _ _ hc _).symm
end GlobalTheory.TorsionForm
