-- Prove2me | Theorems.hex_2c.hex_22.Thm_GlobalTheory_ZH_PreSec_indep_fibre
-- name    : GlobalTheory.ZH.PreSec.indep_fibre
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:33.09309+00:00
-- url     : https://prove2.me/theorems/2c2259eb-1d9c-5719-aa16-fe5dbdfaba76
-- title:
--   Pre Sec: indep fibre
-- statement:
--   The Pre Sec construction uses the indep fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ISupNonzeroLocusSecComb.lean#L65-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ISupNonzeroLocusSecComb.lean#L65-L119

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_8c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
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
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PreSec
open GlobalTheory.Points GlobalTheory.ExpansionLinear
open GlobalTheory.SecAff

theorem GlobalTheory.ZH.PreSec.indep_fibre (hS : SecBaseChangeSt) {S : Scheme.{0}} [IsLocallyNoetherian S] [IsAffine S] (P : PolAV S) {n : ℕ}
    (hn : 1 ≤ n) {J : Type} [Fintype J] (hJ : Fintype.card J = n ^ P.g)
    (s : J → LB.Sec (LPow P.A P.L n (baseOver S)))
    (hs : ∀ σ : LB.Sec (LPow P.A P.L n (baseOver S)), ∃ c : J → Γ((baseOver S).left, ⊤),
      ∀ j, σ.f j = ∑ i, liftFun P.A _ (c i) * (s i).f j)
    {K : Type} [Field K] [IsAlgClosed K] (x : Sp K ⟶ S) (c : J → K)
    (hc : ∀ (r : Sp K ⟶ (baseOver S ⊗ P.A).left) (j), r ≫ (fst (baseOver S) P.A).left = x →
      ⊤ ≤ r ⁻¹ᵁ (LPow P.A P.L n (baseOver S)).U j → ∑ l, c l * valR r _ ((s l).f j) = 0) : c = 0 := by sorry
