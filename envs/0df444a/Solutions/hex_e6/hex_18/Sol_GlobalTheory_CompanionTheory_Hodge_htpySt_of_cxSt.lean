-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.htpySt_of_cxSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:27:32.06546+00:00
-- url     : https://prove2.me/submissions/850a4b3c-e92d-4774-8c09-82316aeedb87

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
import Theorems.hex_70.hex_1b.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_homotopy
import Theorems.hex_ec.hex_c1.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_homotopy_zero
import Theorems.hex_1a.hex_bf.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_P_pull_false
import Theorems.hex_4a.hex_d6.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_P_pull_true
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge
open Prism
namespace GlobalTheory.CompanionTheory.Hodge
theorem _root_.solution : CxSt → HtpySt := by
  intro hC R _ C _ F D _ G m m' θ hθ
  have hx := fun (k : ℕ) (z : Cn F k) ↦
    LinearMap.congr_fun ((hC R C F).2 (D × Bool) (Cyl G) (cylCoef m m' θ hθ) k) z
  simp only [LinearMap.comp_apply] at hx
  refine ⟨fun z hz ↦ ?_, fun n z hz ↦ ?_⟩
  · have h0 := homotopy_zero G (pulln (cylCoef m m' θ hθ) 0 z)
    have a : P G (𝟙 _) (lab 1 0) (pulln (cylCoef m m' θ hθ) 0 z) = pulln m' 0 z := P_pull_true m m' θ hθ 0 z
    have b : P G (𝟙 _) (lab 1 1) (pulln (cylCoef m m' θ hθ) 0 z) = pulln m 0 z := P_pull_false m m' θ hθ 0 z
    rw [← hx, hz, map_zero, map_zero, a, b] at h0
    exact (sub_eq_zero.1 h0.symm).symm
  · have h0 := homotopy G n (pulln (cylCoef m m' θ hθ) (n + 1) z)
    have a : P G (𝟙 _) (lab (n + 2) 0) (pulln (cylCoef m m' θ hθ) (n + 1) z) = pulln m' (n + 1) z :=
      P_pull_true m m' θ hθ (n + 1) z
    have b : P G (𝟙 _) (lab (n + 2) (n + 2)) (pulln (cylCoef m m' θ hθ) (n + 1) z) = pulln m (n + 1) z :=
      P_pull_false m m' θ hθ (n + 1) z
    rw [← hx, hz, map_zero, map_zero, add_zero, a, b] at h0
    exact ⟨-hop G n (pulln (cylCoef m m' θ hθ) (n + 1) z), by rw [map_neg, h0]; abel⟩
end GlobalTheory.CompanionTheory.Hodge
