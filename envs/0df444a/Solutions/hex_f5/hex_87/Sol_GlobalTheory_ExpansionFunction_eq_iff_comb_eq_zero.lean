-- Prove2me | solution 1 for GlobalTheory.ExpansionFunction.eq_iff_comb_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:38:55.63509+00:00
-- url     : https://prove2.me/submissions/a7f327ad-ab72-4f3f-b291-487a29fd5838

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEqIffExpansionEq
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_FieldBaseChange_secScal_iff
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_55.hex_05.Thm_P2M_GlobalTheory_FieldBaseChange_gs_zero__47fb152d3439


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ExpansionFunction
open FieldBaseChange
namespace GlobalTheory.ExpansionFunction
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {X Y Y' : Scheme.{0}} {L : LB X} (hL : L.IsLB)
    {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {φ' : K → (Y' ⟶ X)} {ε : K → ℤ}
    (π : Y ⟶ Spec (CommRingCat.of R)) (π' : Y' ⟶ Spec (CommRingCat.of (FractionRing R))) {p : Y' ⟶ Y}
    (hp : p ≫ π = π' ≫ jK R) (hφ : ∀ k, φ' k = p ≫ φ k) (hinj : ∀ W : Y.Opens, Function.Injective (p.app W))
    (π₀ : Y' ⟶ Spec (CommRingCat.of R)) (h₀ : π₀ = π' ≫ jK R)
    {s s' : LB.Sec (LB.LinComb L φ' ε)} {σ σ' : LB.Sec (LB.LinComb L φ ε)} {r r' : R} (hr : r ≠ 0) (hr' : r' ≠ 0)
    (H : GeneratorPullback.SecScal L φ' ε s φ ε σ p (scal π₀ r)) (H' : GeneratorPullback.SecScal L φ' ε s' φ ε σ' p (scal π₀ r')) :
    s = s' ↔ ∀ j, ∑ i : Fin 2, resTop _ (scal π (![r', -r] i)) * (![σ, σ'] i).f j = 0 := by
  let t : SecOver π' (LB.LinComb L φ' ε) := s
  let t' : SecOver π' (LB.LinComb L φ' ε) := s'
  let τ : SecOver π (LB.LinComb L φ ε) := σ
  let τ' : SecOver π (LB.LinComb L φ ε) := σ'
  have E : pullOver L ε hp hφ τ = algebraMap R (FractionRing R) r • t :=
    (secScal_iff hp hφ hL t τ π₀ _ h₀ r).1 H
  have E' : pullOver L ε hp hφ τ' = algebraMap R (FractionRing R) r' • t' :=
    (secScal_iff hp hφ hL t' τ' π₀ _ h₀ r').1 H'
  have hi : ∀ x : SecOver π (LB.LinComb L φ ε), pullOver L ε hp hφ x = 0 → x = 0 := fun x hx =>
    SecOver.ext _ _ fun j => hinj _ (by
      have e := congrArg (chartFun π' _ j) hx
      have hw := wchart_eq (L := L) hφ j
      refine Geo.Tor.fn_ext fun y hy => ?_
      have hy' : (𝟙 Y' : Y' ⟶ Y') y ∈ LB.wchart L φ' j := hw.ge hy
      have e₂ := congrArg (Geo.Tor.gs (𝟙 Y') y (LB.wchart L φ' j)) e
      refine (Geo.Tor.gs_pull _ p y _ hy _).trans ((gs_pullFn hp hw.le _ (𝟙 Y') y hy').symm.trans
        (e₂.trans ((gs_zero' _ y _ hy').trans ?_)))
      exact ((Geo.Tor.gs_pull _ p y _ hy _).trans (gs_zero' (𝟙 Y' ≫ p) y (LB.wchart L φ j) hy)).symm)
  have ha : algebraMap R (FractionRing R) r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R _)).2 hr
  have ha' : algebraMap R (FractionRing R) r' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R _)).2 hr'
  have key : pullOver L ε hp hφ (r' • τ + (-r) • τ') =
      (algebraMap R (FractionRing R) r * algebraMap R (FractionRing R) r') • (t - t') := by
    rw [map_add, map_smulₛₗ, map_smulₛₗ, E, E', map_neg, smul_smul, smul_smul, smul_sub, sub_eq_add_neg,
      ← neg_smul, neg_mul, mul_comm (algebraMap R (FractionRing R) r')]
  have main : t = t' ↔ r' • τ + (-r) • τ' = 0 := by
    constructor
    · intro h
      exact hi _ (by rw [key, h, sub_self, smul_zero])
    · intro h
      rw [h, map_zero] at key
      exact sub_eq_zero.1 ((smul_eq_zero_iff_right (mul_ne_zero ha ha')).1 key.symm)
  refine main.trans ⟨fun h j => ?_, fun h => SecOver.ext _ _ fun j => ?_⟩
  · rw [Fin.sum_univ_two]
    exact congrArg (chartFun π _ j) h
  · have := h j
    rw [Fin.sum_univ_two] at this
    exact this
end GlobalTheory.ExpansionFunction
