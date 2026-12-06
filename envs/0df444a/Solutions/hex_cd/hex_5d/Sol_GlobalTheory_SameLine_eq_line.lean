-- Prove2me | solution 1 for GlobalTheory.SameLine.eq_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:24:50.611134+00:00
-- url     : https://prove2.me/submissions/223c7382-7805-4e0c-92f6-f80dcd5ffae2

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_5d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoOfEqualSublinesShortExact
import Theorems.hex_6e.hex_74.Thm_GlobalTheory_SameLine_isIso_of_epi
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open Limits
namespace GlobalTheory.SameLine
theorem _root_.solution : ∀ (X : Scheme.{0}) (V L Q L' Q' : X.Modules) (l : L ⟶ V) (m : V ⟶ Q) (w : l ≫ m = 0) (l' : L' ⟶ V) (m' : V ⟶ Q') (w' : l' ≫ m' = 0), (ShortComplex.mk l m w).ShortExact → (ShortComplex.mk l' m' w').ShortExact → IsVB Q 1 → IsVB Q' 1 → l' ≫ m = 0 → ∃ e : L' ≅ L, e.hom ≫ l = l' := by
  intro X V L Q L' Q' l m w l' m' w' hS hS' hQ hQ' h
  have hmono : Mono l := hS.mono_f
  have hmono' : Mono l' := hS'.mono_f
  have hepi : Epi m := hS.epi_g
  obtain ⟨π, hπ⟩ := CokernelCofork.IsColimit.desc' hS'.gIsCokernel m h
  change Q' ⟶ Q at π
  change m' ≫ π = m at hπ
  have : Epi π := epi_of_epi_fac hπ
  have : IsIso π := GlobalTheory.SameLine.isIso_of_epi π hQ' hQ
  have h₂ : l ≫ m' = 0 := by
    rw [← cancel_mono π, Category.assoc]
    rw [hπ, w, zero_comp]
  obtain ⟨f, hf⟩ := KernelFork.IsLimit.lift' hS.fIsKernel l' h
  obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' hS'.fIsKernel l h₂
  change L' ⟶ L at f
  change L ⟶ L' at g
  change f ≫ l = l' at hf
  change g ≫ l' = l at hg
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · rw [← cancel_mono l', Category.assoc, hg, hf, Category.id_comp]
  · rw [← cancel_mono l, Category.assoc, hf, hg, Category.id_comp]
end GlobalTheory.SameLine
