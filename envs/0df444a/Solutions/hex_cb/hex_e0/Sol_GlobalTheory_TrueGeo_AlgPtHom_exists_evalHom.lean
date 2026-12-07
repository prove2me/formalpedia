-- Prove2me | solution 1 for GlobalTheory.TrueGeo.AlgPtHom.exists_evalHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:45:02.936434+00:00
-- url     : https://prove2.me/submissions/42f8a9f4-4fe1-449a-a486-1efefd82b3a6

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_0e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermTopStalkClosedPointTo
import Theorems.hex_c3.hex_8e.Thm_GlobalTheory_TrueGeo_AlgPtHom_germTop_stalkClosedPointTo
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a8.hex_9a.Thm_GlobalTheory_TrueGeo_Base_valAt_stalk
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.AlgPtHom
namespace GlobalTheory.TrueGeo.AlgPtHom
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Y.X.Opens) (y : AlgPt Y) (hx : below y.1 ∈ V),
    ∃ φ : Γ(Y.X, V) →+* AlgebraicClosure F,
      (∀ a, valAt y.1 (fnOf V (gen_mem hx) a) = φ a) ∧
      (∀ b, below y.1 ∉ Y.X.basicOpen b → φ b = 0) ∧
      ∀ c : F, φ ((Y.X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom (algebraMap F Γ(Y.X, ⊤) c)) =
        algebraMap F (AlgebraicClosure F) c := by
  intro F _ _ Y V y hx
  refine ⟨(Scheme.stalkClosedPointTo (R := .of (AlgebraicClosure F)) y.1).hom.comp
    (Y.X.presheaf.germ V (below y.1) hx).hom, ?_, ?_, ?_⟩
  · intro a
    rw [← algebraMap_germ hx a, Base.valAt_stalk]
    rfl
  · intro b hb
    rw [Scheme.mem_basicOpen _ _ _ hx] at hb
    by_contra hne
    exact hb (isUnit_of_map_unit (Scheme.stalkClosedPointTo (R := .of (AlgebraicClosure F)) y.1).hom _
      (isUnit_iff_ne_zero.mpr hne))
  · intro c
    have e1 : Y.X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ Y.X.presheaf.germ V (below y.1) hx =
        Y.X.presheaf.germ ⊤ (below y.1) trivial := TopCat.Presheaf.germ_res _ _ _ _
    have e2 := germTop_stalkClosedPointTo (R := .of (AlgebraicClosure F)) y.1
    have e3 : Y.str.appTop ≫ y.1.appTop = (spMap (algebraMap F (AlgebraicClosure F))).appTop := by
      rw [← Scheme.Hom.comp_appTop, y.2]
    have e4 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))
    have e5 : (Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ Y.str.appTop ≫
        (Y.X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ Y.X.presheaf.germ V (below y.1) hx) ≫
        Scheme.stalkClosedPointTo (R := .of (AlgebraicClosure F)) y.1 =
        CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)) := by
      rw [e1]
      erw [e2]
      rw [← Category.assoc Y.str.appTop]
      erw [e3, e4]
      rw [Iso.inv_hom_id_assoc]
    rw [Var.algebraMap_Γ]
    exact congrArg (fun q => q.hom c) e5
end GlobalTheory.TrueGeo.AlgPtHom
