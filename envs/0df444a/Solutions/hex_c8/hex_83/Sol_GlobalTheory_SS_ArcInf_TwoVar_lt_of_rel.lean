-- Prove2me | solution 1 for GlobalTheory.SS.ArcInf.TwoVar.lt_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:14:54.466961+00:00
-- url     : https://prove2.me/submissions/acc966d0-65e2-4abc-b3da-d6d2612ef51b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b2.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LawsChart
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_16.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgOverHomSurjective
import Definitions.hex_73.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineUnitChartSmoothGroupSchemeStatement
import Definitions.hex_3d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasicOpenFactorFieldPointAffineOpenStatement
import Definitions.hex_00.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcQuotientTwoVariableCoordsStatement
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SubstTwoVariablesIdentitiesStatement
import Definitions.hex_90.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLeadingQuotientWeightedArcsStatement
import Definitions.hex_c2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfinitePowCharEqOneOfAdditiveFamilyStatement
import Definitions.hex_2a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOneParameterSubgroupOfRationalFamilyStatement
import Definitions.hex_e4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcExtendsOfRegularSecondAxisStatement
import Definitions.hex_4c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesGenericRelationChainStatement
import Definitions.hex_02.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightedOrderSlopeComparisonStatement
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinity
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_5a.hex_62.Thm_GlobalTheory_SS_ArcInf_TwoVar_of_rel_one
import Theorems.hex_01.hex_72.Thm_GlobalTheory_SS_ArcInf_const_of_le
import Theorems.hex_bc.hex_f6.Thm_GlobalTheory_SS_ArcInf_le_order_mon
import Theorems.hex_9d.hex_6c.Thm_GlobalTheory_SS_ArcInf_coeff_mon
import Theorems.hex_8a.hex_35.Thm_GlobalTheory_SS_ArcInf_order_mon
import Theorems.hex_8d.hex_86.Thm_GlobalTheory_SS_ArcInf_ne_zero_of_coeff
import Theorems.hex_35.hex_7d.Thm_GlobalTheory_T_exists_leading_quotient_weighted_arcs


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
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ArcInf
variable {k : Type} [Field k]
variable {G : Over (Sp k)} [GrpObj G] (a : algOver k (FractionRing (PowerSeries k)) ⟶ G)
variable {a}
variable {A : Type} [CommRing A] [Algebra k A] {j : algOver k A ⟶ G} {ε : A →ₐ[k] k} {r : ℕ} {f : Fin r → A}
  {h : Fin r → MvPowerSeries (Fin 2) k} {d : MvPowerSeries (Fin 2) k}
variable [IsAlgClosed k]
namespace GlobalTheory.SS.ArcInf
namespace TwoVar
theorem _root_.solution (hc : IsChart G j ε f) (ht : TwoVar j f a h d) (hd : d ≠ 0) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hr : ∀ z w : PowerSeries k, z.order = m → w.order = n → Rel a z w 1) (i : Fin r) :
    MvPowerSeries.weightedOrder (![m, n] : Fin 2 → ℕ) d < MvPowerSeries.weightedOrder (![m, n] : Fin 2 → ℕ) (h i) := by
  by_contra hlt
  have hle := not_lt.1 hlt
  have hi : h i ≠ 0 := by
    intro e
    rw [e, MvPowerSeries.weightedOrder_zero, top_le_iff, MvPowerSeries.weightedOrder_eq_top_iff] at hle
    exact hd hle
  obtain ⟨P₁, Q₁, hP₁, -, h₁⟩ := GlobalTheory.T.exists_leading_quotient_weighted_arcs k m n hm hn 1 (fun _ => d) (h i) hi (fun _ => hle)
  obtain ⟨P₂, Q₂, hP₂, -, h₂⟩ := GlobalTheory.T.exists_leading_quotient_weighted_arcs k m n hm hn 0 Fin.elim0 d hd (fun i => i.elim0)
  obtain ⟨t, ht0⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card (Polynomial.X * P₁ * P₂)
    (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hP₁) hP₂)
    (lt_of_lt_of_le Cardinal.natCast_lt_aleph0 (Cardinal.aleph0_le_mk k))
  simp only [Polynomial.eval_mul, Polynomial.eval_X, ne_eq, mul_eq_zero, not_or] at ht0
  have c1 : PowerSeries.coeff m (PowerSeries.C (1 : k) * PowerSeries.X ^ m : PowerSeries k) = 1 ^ m := by
    rw [coeff_mon, one_pow]
  have c2 : PowerSeries.coeff n (PowerSeries.C t * PowerSeries.X ^ n : PowerSeries k) = 1 ^ n * t := by
    rw [coeff_mon, one_pow, _root_.one_mul]
  obtain ⟨-, y, hy⟩ := h₁ 1 t _ _ one_ne_zero (le_order_mon 1 m) (le_order_mon t n) c1 c2 ht0.1.2
  obtain ⟨hD, -⟩ := h₂ 1 t _ _ one_ne_zero (le_order_mon 1 m) (le_order_mon t n) c1 c2 ht0.2
  obtain ⟨y', hy0, hy'⟩ := ht.of_rel_one hc (const_of_le hm (le_order_mon 1 m)) (const_of_le hn (le_order_mon t n))
    (ne_zero_of_coeff (n := m) (by rw [coeff_mon]; exact one_ne_zero))
    (ne_zero_of_coeff (n := n) (by rw [coeff_mon]; exact ht0.1.1)) hD
    (hr _ _ (order_mon one_ne_zero m) (order_mon ht0.1.1 n)) i
  have e := (hy 0).1
  rw [← hy', ← _root_.mul_assoc] at e
  have e1 : y 0 * y' = 1 := mul_right_cancel₀ hD (e.trans (_root_.one_mul _).symm)
  have e2 := congrArg PowerSeries.constantCoeff e1
  simp [hy0] at e2
end TwoVar
end GlobalTheory.SS.ArcInf
