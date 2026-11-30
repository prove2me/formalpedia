-- Prove2me | solution 1 for GlobalTheory.LieLatCompare.coordBC_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:14:30.097228+00:00
-- url     : https://prove2.me/submissions/917a5e2f-6033-40d3-a75b-4b7cd7806e7d

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Theorems.hex_ef.hex_88.Thm_GlobalTheory_LieLatCompare_dualLiftOver_zR
import Theorems.hex_8f.hex_89.Thm_GlobalTheory_LieLatCompare_tvecOver_add
import Theorems.hex_a0.hex_f9.Thm_GlobalTheory_LieLatCompare_tvecOver_smul
import Theorems.hex_51.hex_7b.Thm_GlobalTheory_LieLatCompare_dualMapR_tvec
import Theorems.hex_c9.hex_d9.Thm_GlobalTheory_LieLatCompare_family_ext
import Theorems.hex_7e.hex_46.Thm_GlobalTheory_LieLatCompare_push_left
import Theorems.hex_8c.hex_ce.Thm_GlobalTheory_LieLatCompare_push_spMap
import Theorems.hex_c7.hex_7e.Thm_GlobalTheory_LieLatCompare_isTan_iff_push
import Theorems.hex_62.hex_6e.Thm_GlobalTheory_LieLatCompare_tvecOver_comp
import Theorems.hex_6f.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetLift_zR
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_c2.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Chart_zR_mem_ker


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LieLatCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (OAct Host Datum SAB SABMap DetCond LieMult IsLieEigen epsPt epsScale Sp)
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G}
variable {S : Type} [CommRing S] [Algebra R S]
namespace GlobalTheory.LieLatCompare
theorem _root_.solution (hx : IsUnivChart G n x) : CoordBC hx S ↔ ChartBCOne (algebraMap R S) G n x := by
  constructor
  · rintro ⟨h1, h2, h3, -, -⟩
    let jm : ∀ m, JetR R (Fin n) m →ₐ[R] JetR S (Fin n) m := fun m =>
      jetLift R (RingHom.ker (jetAug S (Fin n) m)) (ker_jetAug_pow (Fin n) m) (fun j => zR m j)
        (fun j => zR_mem_ker m j)
    let x' := fun m => (push G S (JetR S (Fin n) m)).symm (spMap (jm m) ≫ x m)
    have key : ∀ c, push G S _ (tvec (x := x') c) = tvecOver x c := fun c => by
      rw [tvec, push_spMap, MulEquiv.apply_symm_apply, ← Category.assoc, spMap_comp, tvecOver]
      congr 2
      exact jet_ext fun j => by
        rw [AlgHom.comp_apply, jetLift_zR, dualLiftOver_zR]
        exact dualLift_zR c j
    refine ⟨x', ⟨fun c => ?_, fun w hw => ?_, fun c c' => ?_⟩, fun c => ?_⟩
    · rw [isTan_iff_push, key, h1]
    · refine (existsUnique_congr fun c => ?_).1 (h2 _ ((isTan_iff_push w).1 hw))
      rw [← key, (push G S _).injective.eq_iff]
    · apply (push G S _).injective
      rw [map_mul, key, key, key, h3]
    · rw [← push_left, key, dualMapR_tvec]
  · rintro ⟨x', ⟨h1, h2, h3⟩, h4⟩
    have key : ∀ c, push G S _ (tvec (x := x') c) = tvecOver x c :=
      family_ext (fun c c' => by rw [h3, map_mul]) (tvecOver_add hx)
        (fun r c => by
          rw [show tvec (x := x') (r • c) = spMap (scaleOver S r) ≫ tvec (x := x') c from tvecOver_smul (x := x') r c,
            push_spMap]
          rfl) tvecOver_smul
        (fun c => Over.OverMorphism.ext (by rw [push_left, h4, dualMapR_tvec]))
    refine ⟨fun c => ?_, fun w hw => ?_, tvecOver_add hx, tvecOver_smul, tvecOver_comp hx⟩
    · rw [← key, ← isTan_iff_push]
      exact h1 c
    · obtain ⟨w, rfl⟩ := (push G S _).surjective w
      refine (existsUnique_congr fun c => ?_).1 (h2 _ ((isTan_iff_push w).2 hw))
      rw [← key, (push G S _).injective.eq_iff]
end GlobalTheory.LieLatCompare
