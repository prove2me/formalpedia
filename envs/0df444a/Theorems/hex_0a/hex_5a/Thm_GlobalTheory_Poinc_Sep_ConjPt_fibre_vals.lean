-- Prove2me | Theorems.hex_0a.hex_5a.Thm_GlobalTheory_Poinc_Sep_ConjPt_fibre_vals
-- name    : GlobalTheory.Poinc.Sep.ConjPt.fibre_vals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:54:57.881506+00:00
-- url     : https://prove2.me/theorems/0a5a28f0-1aae-53cb-b15f-8f7de7d42ee2
-- title:
--   Conj Pt: fibre vals
-- statement:
--   The Conj Pt construction uses the fibre vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIsoCarriesSharpPointsToConjugates.lean#L530-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIsoCarriesSharpPointsToConjugates.lean#L530-L566

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugates
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
open GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.ConjPt
open GlobalTheory.UT.SymFrame
open GlobalTheory.VVRank
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V} {K : Type} [Field K] {B : Over (Sp K)} [GrpObj B]

theorem GlobalTheory.Poinc.Sep.ConjPt.fibre_vals {N : ℕ} {b : 𝟙_ (Over (Sp V)) ⟶ D.P.A} (hb : b ^ N = 1) (Ψ : LB.Gen (psiLB D.P N b))
    {κ : LB.Gen (kapLB D (𝟙 D.P.A ^ N) (N ^ 2) 1)} (hκ : Normd κ)
    {κ' : LB.Gen (kapLB D (𝟙 D.P.A ^ (N + 1)) ((N + 1) ^ 2) 1)} (hκ' : Normd κ') (ξ : Γ(Sp V, ⊤)ˣ)
    (h₁ : ∀ (T : Over (Sp V)) (z : T.left) (J), Good D.P.L z J →
      val Ψ (1 : T ⟶ D.P.A).left z J ^ N * val κ (toUnit T ≫ b).left z J = 1)
    (h₂ : ∀ (T : Over (Sp V)) (z : T.left) (J), Good D.P.L z J →
      val Ψ (1 : T ⟶ D.P.A).left z J ^ (N + 2) * val κ' (toUnit T ≫ b).left z J = gm T.hom z ⊤ ξ)
    (ev : V →+* K) {p : B.left ⟶ D.P.A.left} (hp : IsGrpPullback B D.P.A (spMap ev) p)
    {β : 𝟙_ (Over (Sp K)) ⟶ B} (hβ : β.left ≫ p = spMap ev ≫ b.left)
    (z : (𝟙_ (Over (Sp K))).left) (J) (hJ : Good D.P.L z J) :
    val Ψ ((1 : 𝟙_ (Over (Sp K)) ⟶ B).left ≫ p) z J ^ N * val κ (β.left ≫ p) z J = 1 ∧
    (val Ψ ((1 : 𝟙_ (Over (Sp K)) ⟶ B).left ≫ p) z J ^ (N + 2) * val κ' (β.left ≫ p) z J).val =
      GlobalTheory.RatioVal.germConst K z (ev ((Scheme.ΓSpecIso (CommRingCat.of V)).hom.hom ξ.val)) ∧
    ev ((Scheme.ΓSpecIso (CommRingCat.of V)).hom.hom ξ.val) ^ (N ^ 2) = 1 ∧
    val κ ((1 : 𝟙_ (Over (Sp K)) ⟶ B).left ≫ p) z J = 1 ∧ val κ' ((1 : 𝟙_ (Over (Sp K)) ⟶ B).left ≫ p) z J = 1 := by sorry
