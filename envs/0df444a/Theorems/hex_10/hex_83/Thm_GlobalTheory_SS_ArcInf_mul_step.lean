-- Prove2me | Theorems.hex_10.hex_83.Thm_GlobalTheory_SS_ArcInf_mul_step
-- name    : GlobalTheory.SS.ArcInf.mul_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:28:24.344085+00:00
-- url     : https://prove2.me/theorems/1083f83b-ea8a-5567-94a6-c55d09a1734b
-- title:
--   Arc Inf: mul step
-- statement:
--   The Arc Inf construction uses the mul step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/InfiniteTorsionOrCocharacterOfArcAtInfinity.lean#L314-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/InfiniteTorsionOrCocharacterOfArcAtInfinity.lean#L314-L328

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

theorem GlobalTheory.SS.ArcInf.mul_step {m : ℕ} (hm : 1 ≤ m) {Pd : Polynomial k} {P : Fin r → Polynomial k} {ψ : k → (A →ₐ[k] k)}
    (hg : ∀ (s t : k) (z w : PowerSeries k), s ≠ 0 → (m : ℕ∞) ≤ z.order → (m : ℕ∞) ≤ (w - z).order →
        PowerSeries.coeff m z = s ^ m → PowerSeries.coeff m (w - z) = s ^ m * t → Pd.eval t ≠ 0 → w ≠ 0 →
        (∀ i, ψ t (f i) * Pd.eval t = (P i).eval t) ∧ Rel a z w (algOverHom (ψ t) ≫ j)) (z : PowerSeries k) (hz : z.order = m) (t : k) (h0 : t ≠ 0) (ht : Pd.eval (t - 1) ≠ 0) :
    (∀ i, ψ (t - 1) (f i) * Pd.eval (t - 1) = (P i).eval (t - 1)) ∧
      Rel a z (PowerSeries.C (t * PowerSeries.coeff m z) * PowerSeries.X ^ m) (algOverHom (ψ (t - 1)) ≫ j) := by sorry
