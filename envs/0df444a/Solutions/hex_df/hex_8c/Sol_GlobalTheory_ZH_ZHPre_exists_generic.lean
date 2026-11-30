-- Prove2me | solution 1 for GlobalTheory.ZH.ZHPre.exists_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:49:30.449082+00:00
-- url     : https://prove2.me/submissions/2ae38ff7-4a43-4856-a9a0-01aa85274863

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValFGeneric
import Theorems.hex_16.hex_83.Thm_GlobalTheory_ZH_RatModel_exists_eq_spMap_pt
import Theorems.hex_b3.hex_c2.Thm_GlobalTheory_ZH_ZHPre_hom_genericPoint
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω} {U₀ : M.Z.Opens} (Q : ZHPre ρ M U₀)
namespace GlobalTheory.ZH
namespace ZHPre
theorem _root_.solution (hU : (U₀ : Set M.Z).Nonempty) :
    ∃ (K : Type) (_ : Field K) (β : Ω →+* K) (g : Sp K ⟶ pullback ρ.P.A.hom Q.u₀)
      (r : Sp K ⟶ (baseOver (Sp S.R) ⊗ ρ.P.A).left) (jP : ρ.P.L.ι),
      g ≫ pullback.snd _ _ ≫ U₀.ι = spMap β ≫ M.pt ∧
      r ≫ (snd (baseOver (Sp S.R)) ρ.P.A).left = g ≫ pullback.fst _ _ ∧
      Set.range (g ≫ pullback.fst ρ.P.A.hom Q.u₀) ⊆ ρ.P.L.U jP ∧
      ∀ w, (g ≫ Q.φ) w = genericPoint Q.G.left := by
  let K : Type := Q.G.left.residueField (genericPoint Q.G.left)
  let x : Sp K ⟶ Q.G.left := Q.G.left.fromSpecResidueField (genericPoint Q.G.left)
  have hx : ∀ w, x w = genericPoint Q.G.left := fun w => Scheme.fromSpecResidueField_apply _ _
  have hx' : ∀ w, (x ≫ Q.G.hom) w = genericPoint M.Z := fun w => by
    rw [Scheme.Hom.comp_apply, hx, Q.hom_genericPoint]
  obtain ⟨β, hβ⟩ := M.exists_eq_spMap_pt (x ≫ Q.G.hom) hx'
  have hg : genericPoint M.Z ∈ U₀ := (genericPoint_specializes hU.some).mem_open U₀.isOpen hU.some_mem
  have hr : Set.range (x ≫ Q.G.hom) ⊆ Set.range U₀.ι := by
    rintro _ ⟨w, rfl⟩
    rw [hx', Scheme.Opens.range_ι]
    exact hg
  let y : Sp K ⟶ U₀.toScheme := IsOpenImmersion.lift U₀.ι (x ≫ Q.G.hom) hr
  have hy : y ≫ U₀.ι = x ≫ Q.G.hom := IsOpenImmersion.lift_fac _ _ _
  let g : Sp K ⟶ pullback ρ.P.A.hom Q.u₀ := Q.cart.1.lift x y hy.symm
  have hg1 : g ≫ Q.φ = x := Q.cart.1.lift_fst x y hy.symm
  have hg2 : g ≫ pullback.snd _ _ = y := Q.cart.1.lift_snd x y hy.symm
  obtain ⟨jP, hj⟩ := exists_le_preimage_of_iSup_eq_top (g ≫ pullback.fst ρ.P.A.hom Q.u₀) ρ.P.isLB.cover
  refine ⟨K, inferInstance, β, g, pullback.lift ((g ≫ pullback.fst _ _) ≫ ρ.P.A.hom) (g ≫ pullback.fst _ _)
    (Category.comp_id _), jP, ?_, pullback.lift_snd _ _ _, (top_le_preimage_iff _ _).1 hj, fun w => hg1 ▸ hx w⟩
  rw [← Category.assoc, hg2, hy, hβ]
end ZHPre
end GlobalTheory.ZH
