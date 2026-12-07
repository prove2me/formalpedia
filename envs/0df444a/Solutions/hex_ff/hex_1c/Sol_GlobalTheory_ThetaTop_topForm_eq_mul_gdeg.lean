-- Prove2me | solution 1 for GlobalTheory.ThetaTop.topForm_eq_mul_gdeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:31:48.298399+00:00
-- url     : https://prove2.me/submissions/067dd523-dcfb-4f03-a4ad-9a7aca40f244

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
import Definitions.hex_52.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormIntegralDegree
import Theorems.hex_fc.hex_9a.Thm_GlobalTheory_ThetaTop_glueMeas_univ_eq
import Theorems.hex_71.hex_c4.Thm_GlobalTheory_AlgChart_chernDens_trans
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_5c.hex_af.Thm_GlobalTheory_HermLB_Isometric_gdeg_eq
import Theorems.hex_c1.hex_71.Thm_GlobalTheory_TorsionForm_gdeg_eq
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaTop
namespace GlobalTheory.ThetaTop
theorem _root_.solution : ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k), IsRegSurf p → ∀ (N : HermLB p) (ρ : ∀ σ : k →+* ℂ, AlgChart p σ 1 → CxPts p σ → ℝ) (I l : ℝ), IsTopForm ρ I → (∀ (σ : k →+* ℂ) (y : CxPts p σ), ∃ c : AlgChart p σ 1, y ∈ c.e.source ∧ ρ σ c y = l * c.chernDens (N.φ σ) y) → I = l * gdeg N 1 := by
  intro k _ S p hp N ρ I l hI hρ
  have hall : ∀ σ (c : AlgChart p σ 1) y, y ∈ c.e.source → ρ σ c y = l * c.chernDens (N.φ σ) y := by
    intro σ c y hy
    obtain ⟨c', hy', hc'⟩ := hρ σ y
    rw [(hI.1 σ c).2 c' y hy hy', hc', c.chernDens_trans c' (N.cInf σ) hy hy']
    ring
  rw [hI.2.2, gdeg_eq, mul_finsum]
  refine finsum_congr fun σ => ?_
  rw [UnitsInt.univ, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  rcases le_or_gt 0 l with hl | hl
  · have key : ∀ ε : ℤˣ, ChartGlue.glueMeas (fun c : AlgChart p σ 1 => c.e)
        (fun c y => ENNReal.ofReal ((ε : ℤ) * ρ σ c y)) univ = ENNReal.ofReal l *
        ChartGlue.glueMeas (fun c : AlgChart p σ 1 => c.e)
        (fun c y => ENNReal.ofReal ((ε : ℤ) * c.chernDens (N.φ σ) y)) univ := fun ε =>
      glueMeas_univ_eq _ ENNReal.ofReal_ne_top fun c y hy => by
        rw [hall σ c y hy, ← ENNReal.ofReal_mul hl]
        ring_nf
    rw [key, key, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hl]
    ring
  · have key : ∀ ε : ℤˣ, ChartGlue.glueMeas (fun c : AlgChart p σ 1 => c.e)
        (fun c y => ENNReal.ofReal ((ε : ℤ) * ρ σ c y)) univ = ENNReal.ofReal (-l) *
        ChartGlue.glueMeas (fun c : AlgChart p σ 1 => c.e)
        (fun c y => ENNReal.ofReal (((-ε : ℤˣ) : ℤ) * c.chernDens (N.φ σ) y)) univ := fun ε =>
      glueMeas_univ_eq _ ENNReal.ofReal_ne_top fun c y hy => by
        rw [hall σ c y hy, ← ENNReal.ofReal_mul (by linarith)]
        push_cast
        ring_nf
    rw [key, key, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), neg_neg]
    push_cast
    ring
end GlobalTheory.ThetaTop
