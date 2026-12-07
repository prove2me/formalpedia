-- Prove2me | solution 1 for GlobalTheory.TrueGeo.InducedSemiPos.semiPos_pull_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:48:52.183091+00:00
-- url     : https://prove2.me/submissions/9d632893-7b40-478c-818c-79ff27685f28

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
import Theorems.hex_48.hex_3b.Thm_GlobalTheory_TrueGeo_InducedSemiPos_exists_chart_levi
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_64.hex_b2.Thm_GlobalTheory_Weight_IsSmooth_semiPos_of_exists
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open Set Filter Topology GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.InducedSemiPos
variable {k k' : Type} [CommRing k] [CommRing k'] {ρ : k →+* k'} {X Z : Scheme.{0}} {p : X ⟶ Sp k}
  {q : Z ⟶ Sp k'} {j : Z ⟶ X} {σ : k →+* ℂ} {τ : k' →+* ℂ} {D : ℕ} {m : CxPts q τ → CxPts p σ}
namespace GlobalTheory.TrueGeo.InducedSemiPos
theorem _root_.solution (H : IsPullback j q p (spMap ρ)) (hm : ∀ z, (m z).1 = z.1 ≫ j)
    (hs : Function.Surjective m) (R : AnRead p σ D) (R' : AnRead q τ D) {B : LB X} {φ : Weight p σ B}
    {φ' : Weight q τ (B.pull j)} (hφ' : φ'.IsSmooth R')
    (e : ∀ i z, φ'.φ i z = φ.φ (i PUnit.unit) (m z)) :
    φ'.SemiPos R' ↔ φ.SemiPosReg D := by
  have hi {a : B.ι} {z : CxPts q τ} (h : m z ∈ ptsIn p σ (B.U a)) : z ∈ ptsIn q τ ((B.pull j).U fun _ => a) :=
    ptsIn_mono (fun _ hx => mem_iInter.2 fun _ => hx) ((mem_ptsIn_preimage hm).2 h)
  refine ⟨fun h a c y hy ξ => ?_, fun h => hφ'.semiPos_of_exists fun z => ?_⟩
  · obtain ⟨z, rfl⟩ := hs y
    obtain ⟨c', hz', hl⟩ := exists_chart_levi H hm c hy.1
    exact (h.chart hφ' hz' (hi hy.2) ξ).trans_eq
      ((congrArg (c'.levi · z ξ) (funext (e _))).trans (hl _ ξ))
  · obtain ⟨a, ha⟩ := R.cover (m z)
    obtain ⟨c', hz', hl⟩ := exists_chart_levi H hm (R.chart a) ha
    refine ⟨c', _, hz', hi (mem_pick φ.isLB (m z)), fun ξ => ?_⟩
    have h₁ : c'.levi (φ'.φ fun _ => pick φ.isLB (m z)) z ξ = (R.chart a).levi (φ.φ (pick φ.isLB (m z))) (m z) ξ :=
      (congrArg (c'.levi · z ξ) (funext (e _))).trans (hl _ ξ)
    exact le_of_le_of_eq (h _ (R.chart a) _ ⟨ha, mem_pick φ.isLB (m z)⟩ ξ) h₁.symm
end GlobalTheory.TrueGeo.InducedSemiPos
