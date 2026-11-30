-- Prove2me | solution 1 for GlobalTheory.locDens_eq_of_eq_add_const_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:21:37.257857+00:00
-- url     : https://prove2.me/submissions/24d8fa7d-74c6-448c-b970-fc922aded0ed

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (B : FinHolAtlas n Y) (Φ Φ' : LocPot Y) (j : Fin B.n)
    (T : Set Y) (hT : IsOpen T) (c : ℝ) (hc : ∀ x, ∀ y ∈ T, Φ.φ x y = Φ'.φ x y + c)
    (w : Fin n → ℂ) (hw : w ∈ (B.chart j).target ∩ (B.chart j).symm ⁻¹' T) :
    locDens B (fun _ => Φ) j w = locDens B (fun _ => Φ') j w := by
  have hopen : IsOpen ((B.chart j).target ∩ (B.chart j).symm ⁻¹' T) :=
    (B.chart j).isOpen_inter_preimage_symm hT
  set x := (B.chart j).symm w
  have hev : (fun y' => Φ.φ x ((B.chart j).symm y')) =ᶠ[nhds w]
      fun y' => Φ'.φ x ((B.chart j).symm y') + c := by
    filter_upwards [hopen.mem_nhds hw] with y' hy'
    exact hc x _ hy'.2
  have h1 : fderiv ℝ (fun y' => Φ.φ x ((B.chart j).symm y')) =ᶠ[nhds w]
      fderiv ℝ (fun y' => Φ'.φ x ((B.chart j).symm y')) := by
    have e1 := hev.fderiv (𝕜 := ℝ)
    have e2 : (fderiv ℝ fun y' => Φ'.φ x ((B.chart j).symm y') + c) =
        fderiv ℝ (fun y' => Φ'.φ x ((B.chart j).symm y')) := funext fun _ => fderiv_add_const c
    rw [e2] at e1
    exact e1
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  unfold locDens maDens hessC
  simp only [x] at h2
  beta_reduce
  simp only [h2]
end GlobalTheory
