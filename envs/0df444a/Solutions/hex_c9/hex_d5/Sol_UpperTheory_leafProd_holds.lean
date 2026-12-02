-- Prove2me | solution 1 for UpperTheory.leafProd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:45:02.317157+00:00
-- url     : https://prove2.me/submissions/19367138-60a1-456e-bfa5-95b5a368a0f4

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_fd.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SlopeTestRemainingChoices
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SectionsBijectiveDisjointCover
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologyRepresentatives
import Definitions.hex_5d.hex_34.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentativesAdditive
import Definitions.hex_95.hex_83.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LeafProdHolds
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_T_chosenInjectiveResolutionEtaleSheaf_sections_exactness
import Theorems.hex_78.hex_ac.Thm_GlobalTheory_T_cocycle_ev_d_eq_zero_and_mk_eq_zero_iff
import Theorems.hex_76.hex_16.Thm_GlobalTheory_T_cup_eq_class_of_isAW
import Theorems.hex_31.hex_d3.Thm_GlobalTheory_T_degreeZeroSectionClass_properties
import Theorems.hex_3d.hex_2b.Thm_GlobalTheory_T_etaleCochainEvalOnSimplex_basic_properties
import Theorems.hex_82.hex_74.Thm_GlobalTheory_T_etaleSheafSections_ext_and_glue
import Theorems.hex_ba.hex_01.Thm_GlobalTheory_T_free_sections_ext_res_map
import Theorems.hex_38.hex_20.Thm_GlobalTheory_T_tateTwistResolutionPairing_spec_and_cup_unique
import Theorems.hex_4d.hex_7d.Thm_GlobalTheory_T_tateTwistUnitClass_rootClass_spec
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_T_tateTwist_sections_locally_generated
import Theorems.hex_f5.hex_77.Thm_UpperTheory_cohomology_representatives
import Theorems.hex_04.hex_d7.Thm_UpperTheory_representatives_additive
import Theorems.hex_44.hex_b3.Thm_UpperTheory_sections_bijective_disjoint_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Et
namespace UpperTheory
theorem _root_.solution :
    LeafProd := by
  intro _ R _ F Y ι V j _ hd hc n
  have A : SlopeTestRemainingChoices := ⟨GlobalTheory.T.etaleSheafSections_ext_and_glue, GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness, GlobalTheory.T.free_sections_ext_res_map, GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties, GlobalTheory.T.cocycle_ev_d_eq_zero_and_mk_eq_zero_iff,
    GlobalTheory.T.degreeZeroSectionClass_properties, GlobalTheory.T.cup_eq_class_of_isAW, GlobalTheory.T.tateTwist_sections_locally_generated, GlobalTheory.T.tateTwistResolutionPairing_spec_and_cup_unique, GlobalTheory.T.tateTwistUnitClass_rootClass_spec⟩
  have hsec := fun G : Shv R => UpperTheory.sections_bijective_disjoint_cover R G V j hd hc
  have hr := fun U : Scheme.{0} => UpperTheory.cohomology_representatives A R (res R F) U (n - 1) n (n + 1) (by omega) rfl
  have hp := fun {A' B' : Scheme.{0}} (g : A' ⟶ B') => (UpperTheory.representatives_additive A).1 R F g n
  have hnat : ∀ {G G' : Shv R} (φ : G ⟶ G') {A' B' : Scheme.{0}} (k : A' ⟶ B') (x : Sec G B'),
      Sec.map φ (Sec.res k x) = Sec.res k (Sec.map φ x) := by
    intro G G' φ A' B' k x
    exact ConcreteCategory.congr_hom (φ.hom.naturality k.op) x
  have hadd : ∀ {G : Shv R} {A' B' : Scheme.{0}} (k : A' ⟶ B') (x y : Sec G B'),
      Sec.res k (x + y) = Sec.res k x + Sec.res k y := by
    intro G A' B' k x y
    exact map_add _ x y
  have hzero : ∀ {G G' : Shv R} (φ : G ⟶ G') {A' : Scheme.{0}}, Sec.map φ (0 : Sec G A') = 0 := by
    intro G G' φ A'
    exact map_zero _
  have hzero' : ∀ {G : Shv R} {A' B' : Scheme.{0}} (k : A' ⟶ B'), Sec.res k (0 : Sec G B') = 0 := by
    intro G A' B' k
    exact map_zero _
  constructor
  · intro x x' h
    obtain ⟨z, hz⟩ := (hr Y).2.1 x
    obtain ⟨z', hz'⟩ := (hr Y).2.1 x'
    have hy : ∀ a, ∃ y : Sec ((res R F).X (n - 1)) (V a),
        Sec.res (j a) z = Sec.res (j a) z' + Sec.map ((res R F).d (n - 1) n) y := by
      intro a
      have h1 := hp (j a) z x hz
      have h2 := hp (j a) z' x' hz'
      exact ((hr (V a)).2.2.2.1 _ _ _ _ h1 h2).2.2.1 (congrFun h a)
    choose y hy using hy
    obtain ⟨Y', hY⟩ := (hsec ((res R F).X (n - 1))).2 y
    have hzz : z = z' + Sec.map ((res R F).d (n - 1) n) Y' := by
      apply (hsec ((res R F).X n)).1
      funext a
      have hYa : Sec.res (j a) Y' = y a := congrFun hY a
      change Sec.res (j a) z = Sec.res (j a) (z' + Sec.map ((res R F).d (n - 1) n) Y')
      rw [hadd, ← hnat, hYa]
      exact hy a
    exact ((hr Y).2.2.2.1 _ _ _ _ hz hz').2.2.2 ⟨Y', hzz⟩
  · intro c
    have hz := fun a => (hr (V a)).2.1 (c a)
    choose z hz using hz
    obtain ⟨Z, hZ⟩ := (hsec ((res R F).X n)).2 z
    have hZa : ∀ a, Sec.res (j a) Z = z a := fun a => congrFun hZ a
    have hcl : Sec.map ((res R F).d n (n + 1)) Z = 0 := by
      apply (hsec ((res R F).X (n + 1))).1
      funext a
      change Sec.res (j a) (Sec.map ((res R F).d n (n + 1)) Z) = Sec.res (j a) 0
      rw [← hnat, hZa, hzero']
      exact ((hr (V a)).2.2.1 _ _ (hz a)).1
    obtain ⟨C, hC⟩ := (hr Y).1 Z hcl
    refine ⟨C, ?_⟩
    funext a
    have h1 := hp (j a) Z C hC
    rw [hZa] at h1
    refine ((hr (V a)).2.2.2.1 _ _ _ _ h1 (hz a)).2.2.2 ⟨0, ?_⟩
    rw [hzero, add_zero]
end UpperTheory
