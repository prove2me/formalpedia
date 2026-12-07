-- Prove2me | solution 1 for GlobalTheory.ThetaDoubling.ex_dbl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:32:42.183495+00:00
-- url     : https://prove2.me/submissions/b8b33d84-0eda-49ad-853e-db72bb3243a6

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_34.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTateMetricPeriodFormula
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_de.hex_1a.Thm_GlobalTheory_ThetaRR_dbl_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory.Points (PtsOver)
open MonObj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaDoubling
variable {k : Type} [CommRing k] {S : Scheme.{0}} {p : S ⟶ Sp k}
namespace GlobalTheory.ThetaDoubling
theorem _root_.solution (P : PPAS S) {h : VMetric p (omega P.A) P.g} {σ : k →+* ℂ} {c : AlgChart p σ 1}
    {τ : V 1 → Matrix (Fin P.g) (Fin P.g) ℂ} {ex : Pt (V 1) P.g → CxPts (P.A.hom ≫ p) σ}
    (hc : IsPeriodChart h c τ ex) {v : V 1} (hv : v ∈ c.e.target) (z : Fin P.g → ℂ) :
    ex (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.mulN 2 (v, z)) = PtsOver.map (dbl P) (dbl_comp P p) _ (ex (v, z)) := by
  obtain ⟨-, -, H⟩ := hc
  obtain ⟨h1, h2, -, -, -⟩ := H v hv
  let x : Over.mk (c.e.symm v).1 ⟶ P.A := Over.homMk (ex (v, z)).1 (h1 z)
  have e := h2 z z x x rfl rfl
  have e2 : x ≫ ReciprocityTheory.ChartRestriction.G.Out.mulA P.A 2 = x * x := by
    rw [ReciprocityTheory.ChartRestriction.G.Out.mulA, MonObj.comp_pow, Category.comp_id, pow_two]
  apply Subtype.ext
  change (ex (v, (2:ℤ) • z)).1 = (ex (v, z)).1 ≫ dbl P
  have : (2:ℤ) • z = z + z := by rw [two_zsmul]
  rw [this, ← e, ← e2]
  rfl
end GlobalTheory.ThetaDoubling
