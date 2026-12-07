-- Prove2me | solution 1 for GlobalTheory.SurfacePoints.finite_compl_ptsIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:23:20.842241+00:00
-- url     : https://prove2.me/submissions/1a4dfd8b-cde7-4318-b8c9-82680d364e8a

import Mathlib
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
import Definitions.hex_1b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsOffOpenFinite
import Theorems.hex_00.hex_af.Thm_GlobalTheory_SurfacePoints_finite_hom
import Theorems.hex_dd.hex_02.Thm_GlobalTheory_SurfacePoints_finite_charZero
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.SurfacePoints
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} [IsIntegral X]
namespace GlobalTheory.SurfacePoints
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) [IsIntegral X],
    IsArithVar p 1 → ∀ U : X.Opens, genericPoint X ∈ U → ∀ σ : k →+* ℂ, (ptsIn p σ U)ᶜ.Finite := by
  intro k _ X p _ hX U hU σ
  have hF := finite_charZero hX hU
  have := hF.to_subtype
  have (x : {x : X | x ∉ U ∧ CharZero (X.residueField x)}) :
      Finite (X.residueField x.1 ⟶ CommRingCat.of ℂ) := finite_hom hX fun e => x.2.1 (e ▸ hU)
  refine ((finite_range fun s : Σ x : {x : X | x ∉ U ∧ CharZero (X.residueField x)},
    (X.residueField x.1 ⟶ CommRingCat.of ℂ) => (Scheme.SpecToEquivOfField ℂ X).symm ⟨s.1.1, s.2⟩).preimage
    Subtype.val_injective.injOn).subset fun y hy => ?_
  exact ⟨⟨⟨_, mt mem_ptsIn.2 hy, (Scheme.SpecToEquivOfField ℂ X y.1).2.hom.charZero⟩,
    (Scheme.SpecToEquivOfField ℂ X y.1).2⟩, (Scheme.SpecToEquivOfField ℂ X).symm_apply_apply y.1⟩
end GlobalTheory.SurfacePoints
