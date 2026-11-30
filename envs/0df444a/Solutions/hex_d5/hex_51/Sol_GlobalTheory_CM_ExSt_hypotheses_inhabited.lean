-- Prove2me | solution 1 for GlobalTheory.CM.ExSt.hypotheses_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:53:12.09037+00:00
-- url     : https://prove2.me/submissions/45f2e8e3-d3bc-43f8-b469-45b48c99eed8

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Theorems.hex_bb.hex_ee.Thm_GlobalTheory_CM_ExSt_hypotheses_of_datum
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_CM_CyclotomicTwentyEight_exists_datum
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_CM_LatModel_exists_datum
import Theorems.hex_1e.hex_58.Thm_GlobalTheory_PeriodDatum_exists_datum
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM
open GlobalTheory.CM.ExSt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.ExSt
theorem _root_.solution :
    (∃ (D : Datum LatModel.host) (_ : Level LatModel.host), D.p = 0 ∧ D.q = 1) ∧
    ∃ (D : Datum LatModel.host) (l : Level LatModel.host), D.p = 1 ∧ D.q = 0 ∧ (N1ab → N1c →
      ∃ (Xo : Moduli D l) (g : ℕ) (ty : Fin g → (LatModel.CyclotomicFieldTwentyEight →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty)
        (i : Fin FU.n) (Pe : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty Pe) (Z : CMLat hP D.p D.q),
        Nontrivial (FU.Di i).La ∧ ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1) := by
  obtain ⟨D, hp, hq⟩ := LatModel.exists_datum
  obtain ⟨l⟩ : Nonempty (Level LatModel.host) := inferInstance
  exact ⟨⟨LatModel.negDatum D, l, hq, hp⟩, D, l, hp, hq, fun h₁ h₂ => hypotheses_of_datum h₁ h₂ D hp hq l⟩
end GlobalTheory.CM.ExSt
