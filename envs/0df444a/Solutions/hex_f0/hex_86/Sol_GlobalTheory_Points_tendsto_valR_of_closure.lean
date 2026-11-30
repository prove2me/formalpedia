-- Prove2me | solution 1 for GlobalTheory.Points.tendsto_valR_of_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:29:15.474857+00:00
-- url     : https://prove2.me/submissions/c3cc3967-675a-4d59-91c9-94dbd6dbe47b

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_b4.hex_79.Thm_GlobalTheory_Points_valR_neg
import Theorems.hex_e6.hex_66.Thm_GlobalTheory_Points_valR_one
import Theorems.hex_d1.hex_10.Thm_GlobalTheory_Points_valR_zero
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CommRingCat.HomTopology
variable {C : Type} [CommRing C] [TopologicalSpace C] {X Y : Scheme.{0}}
variable [IsTopologicalRing C]
namespace GlobalTheory.Points
theorem _root_.solution {B : Type*} {e : B → (Sp C ⟶ X)} {l : Filter B} {x : Sp C ⟶ X}
    {U : X.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U) (hl : ∀ᶠ b in l, ⊤ ≤ e b ⁻¹ᵁ U) {s : Set Γ(X, U)}
    (H : ∀ f ∈ s, Tendsto (fun b => valR (e b) U f) l (𝓝 (valR x U f))) {f : Γ(X, U)}
    (hf : f ∈ Subring.closure s) : Tendsto (fun b => valR (e b) U f) l (𝓝 (valR x U f)) := by
  induction hf using Subring.closure_induction with
  | mem f hf => exact H f hf
  | zero =>
    rw [valR_zero x U hx]
    exact tendsto_const_nhds.congr' (hl.mono fun b hb => (valR_zero _ U hb).symm)
  | one =>
    rw [valR_one x U hx]
    exact tendsto_const_nhds.congr' (hl.mono fun b hb => (valR_one _ U hb).symm)
  | add f g _ _ hf hg =>
    rw [valR_add x U hx]
    exact (hf.add hg).congr' (hl.mono fun b hb => (valR_add _ U hb f g).symm)
  | neg f _ hf =>
    rw [valR_neg x U hx]
    exact hf.neg.congr' (hl.mono fun b hb => (valR_neg _ U hb f).symm)
  | mul f g _ _ hf hg =>
    rw [valR_mul x U hx]
    exact (hf.mul hg).congr' (hl.mono fun b hb => (valR_mul _ U hb f g).symm)
end GlobalTheory.Points
