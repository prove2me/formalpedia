-- Prove2me | solution 1 for GlobalTheory.CxPts.holo_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:45.566043+00:00
-- url     : https://prove2.me/submissions/54007d2d-efad-4609-a023-63da4019438e

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicSections
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_42.hex_36.Thm_GlobalTheory_CxPts_mem_ptsIn_basicOpen
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open GlobalTheory.CxPts
variable (p : Y ⟶ Sp k) (σ : k →+* ℂ)
variable {p σ} {U W : Y.Opens} {y : CxPts p σ}
namespace GlobalTheory.CxPts
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (hU : IsAffineOpen U)
    {T : Set E} (hT : IsOpen T) {s : E → CxPts p σ} (hs : ∀ v ∈ T, s v ∈ ptsIn p σ U)
    (hd : ∀ a : Γ(Y, U), DifferentiableOn ℂ (ev p σ U a ∘ s) T) :
    ContinuousOn s T ∧ ∀ (W : Y.Opens) (f : Γ(Y, W)),
      DifferentiableOn ℂ (ev p σ W f ∘ s) (T ∩ s ⁻¹' ptsIn p σ W) := by
  have hc : ContinuousOn s T := fun v hv => ContinuousAt.continuousWithinAt (tendsto_subtype_rng.2
    (tendsto_of_isAffineOpen hU (hs v hv) (eventually_of_mem (hT.mem_nhds hv) hs) fun f =>
      ((hd f).differentiableAt (hT.mem_nhds hv)).continuousAt))
  refine ⟨hc, fun W f v hv => DifferentiableAt.differentiableWithinAt ?_⟩
  obtain ⟨h, hhW, hh⟩ := hU.exists_basicOpen_le (V := W) ⟨_, mem_ptsIn.1 hv.2⟩
    (mem_ptsIn.1 (hs v hv.1))
  have hB : s v ∈ ptsIn p σ (Y.basicOpen h) := mem_ptsIn.2 hh
  have := hU.isLocalization_basicOpen h
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj h (resG Y hhW f)
  have hda := fun a => (hd a).differentiableAt (hT.mem_nhds hv.1)
  have hq : DifferentiableAt ℂ (fun w => ev p σ U a (s w) * (ev p σ U h (s w) ^ n)⁻¹) v :=
    (hda a).mul (((hda h).pow n).inv (pow_ne_zero n ((mem_ptsIn_basicOpen (hs v hv.1) h).1 hB)))
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [(hc.continuousAt (hT.mem_nhds hv.1)).preimage_mem_nhds
    ((isOpen_ptsIn _).mem_nhds hB)] with w hw
  have ha' : resG Y hhW f * resG Y (Y.basicOpen_le h) h ^ n = resG Y (Y.basicOpen_le h) a := ha
  have e := congrArg (evHom hw) ha'
  rw [map_mul, map_pow, ← ev_eq, ← ev_eq, ← ev_eq, ev_res _ hw, ev_res _ hw, ev_res _ hw] at e
  exact (eq_mul_inv_iff_mul_eq₀
    (pow_ne_zero n ((mem_ptsIn_basicOpen (ptsIn_mono (Y.basicOpen_le h) hw) h).1 hw))).2 e
end GlobalTheory.CxPts
