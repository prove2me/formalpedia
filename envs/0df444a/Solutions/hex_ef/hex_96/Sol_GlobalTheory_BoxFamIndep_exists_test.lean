-- Prove2me | solution 1 for GlobalTheory.BoxFamIndep.exists_test
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:05:13.759498+00:00
-- url     : https://prove2.me/submissions/4bc3af41-d4eb-4b7d-8d56-b44ca5ff8135

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxProductLinearIndependent
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxSec
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxFamLinearIndependent
import Theorems.hex_52.hex_62.Thm_GlobalTheory_BoxFamIndep_exists_tensor_pow
import Theorems.hex_d6.hex_b7.Thm_GlobalTheory_BoxIndep_eq_zero_of_germOf
import Theorems.hex_98.hex_c8.Thm_GlobalTheory_BoxIndep_exists_tensor_pow
import Theorems.hex_a5.hex_1a.Thm_GlobalTheory_BoxIndep_fromSpecStalk_comp
import Theorems.hex_df.hex_68.Thm_GlobalTheory_BoxIndep_fromSpecStalk_mem
import Theorems.hex_85.hex_63.Thm_GlobalTheory_BoxIndep_germOf_map
import Theorems.hex_c3.hex_b8.Thm_GlobalTheory_BoxIndep_gs_fromSpecStalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.BoxFamIndep
open ReciprocityTheory.ChartRestriction.G.Geo.Tor BoxIndep
variable {X Z : Scheme.{0}}
namespace GlobalTheory.BoxFamIndep
theorem _root_.solution {F : Type} [Field F] (p : X ⟶ Spec (CommRingCat.of F)) (x : X) {A : Type} {U : A → X.Opens}
    (hx : ∀ α, x ∈ U α) {m : ℕ} (s : ∀ α, Fin m → Γ(X, U α))
    (hs : ∀ c : Fin m → F, (∀ α, ∑ l, germOf p x (c l) * gs (𝟙 X) x (U α) (s α l) = 0) → c = 0) (j : ℕ) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of F)) (r : Fin j → (Z ⟶ X)), (∀ i, r i ≫ p = q) ∧
      (∀ i z α, r i z ∈ U α) ∧ ∀ c : (Fin j → Fin m) → F,
        (∀ (α : Fin j → A) z, ∑ a, germOf q z (c a) * ∏ i, gs (r i) z (U (α i)) (s (α i) (a i)) = 0) → c = 0 := by
  let : Algebra F (X.presheaf.stalk x) := (germOf p x).toAlgebra
  obtain ⟨B, _, _, em, h⟩ := exists_tensor_pow F _ (fun α l => gs (𝟙 X) x (U α) (s α l))
    (fun c hc => hs c fun α => by
      have := hc α
      simp only [Algebra.smul_def] at this
      exact this) j
  refine ⟨Spec (CommRingCat.of B), Spec.map (CommRingCat.ofHom (algebraMap F B)),
    fun i => (Spec.map (CommRingCat.ofHom (em i).toRingHom) : _ ⟶ Spec (X.presheaf.stalk x)) ≫ X.fromSpecStalk x,
    fun i => ?_, fun i z α => fromSpecStalk_mem x (hx α) _, fun c hc => ?_⟩
  · rw [Category.assoc, fromSpecStalk_comp]
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext a
    exact (em i).commutes a
  · refine h c fun α => eq_zero_of_germOf (B := CommRingCat.of B) _ fun z => ?_
    rw [← hc α z, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def, map_mul, map_prod]
    congr 1
    · rw [← Category.id_comp (Spec.map _), germOf_map]; rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [gs_fromSpecStalk x (hx _)]
      exact (germOf_map (B := X.presheaf.stalk x) (𝟙 _) (CommRingCat.ofHom (em i).toRingHom) z _).symm
end GlobalTheory.BoxFamIndep
