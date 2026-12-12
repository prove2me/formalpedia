-- Prove2me | Theorems.hex_11.hex_06.Thm_GlobalTheory_Poinc_Sep_ConjPt_exists_vals
-- name    : GlobalTheory.Poinc.Sep.ConjPt.exists_vals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:21:21.047655+00:00
-- url     : https://prove2.me/theorems/11063e1f-9194-5e1c-813c-c957dfd2718d
-- title:
--   Conj Pt: exists vals
-- statement:
--   The Conj Pt construction uses the exists vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIsoCarriesSharpPointsToConjugates.lean#L359-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIsoCarriesSharpPointsToConjugates.lean#L359-L456

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open GlobalTheory.UT.CoefBasic GlobalTheory.TorusExt GlobalTheory.VVRank
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}
attribute [local instance] GlobalTheory.TorusExt.gtGroup

theorem GlobalTheory.Poinc.Sep.ConjPt.exists_vals [IsLocalRing V] {θ : Th D.P} (hθ : GenAll D.P θ) (N : ℕ) (χ : D.X)
    (s : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D (FractionRing V) χ) (DegPre.famε 1))) {C : Type}
    (g : C → GtPtF D (FractionRing V)) (b : C → (𝟙_ (Over (Sp V)) ⟶ D.P.A)) (hgb : ∀ c, (g c).b = toUnit _ ≫ b c)
    (w : ∀ c, Frm D (FractionRing V) 1 (g c).b) (Ψ : ∀ c, LB.Gen (psiLB D.P N (b c))) (hΨ : ∀ c, (Ψ c).IsGen)
    (vΨ : ∀ c z J, Good D.P.L z J → val (Ψ c) (toUnit (TF (R := V) (FractionRing V)) ≫ D.c χ).left z J =
      (val ((g c).s χ) (𝟙 _) z J * val (w c) (𝟙 _) z J) ^ N)
    (T : C → V) (hT : ∀ c, IsCoef 1 (g c) (w c) χ s (algebraMap V (FractionRing V) (T c))) :
    ∃ (ρ : LB.Gen (LB.LinComb D.P.L (fun _ : Fin 1 => (D.c χ).left) (fun _ => -1))) (a : C → Γ(Sp V, ⊤)),
      (∀ c c', T c ^ N * (Scheme.ΓSpecIso (CommRingCat.of V)).hom.hom (a c') =
        T c' ^ N * (Scheme.ΓSpecIso (CommRingCat.of V)).hom.hom (a c)) ∧
      ∀ c (T : Over (Sp V)) (z : T.left) (J), Good D.P.L z J →
        gs T.hom z ⊤ (a c) = sval θ ((toUnit T ≫ b c) * (toUnit _ ≫ D.c χ)).left z J ^ N *
          (val (Ψ c) (toUnit T ≫ D.c χ).left z J * val ρ T.hom z J ^ N).val := by sorry
