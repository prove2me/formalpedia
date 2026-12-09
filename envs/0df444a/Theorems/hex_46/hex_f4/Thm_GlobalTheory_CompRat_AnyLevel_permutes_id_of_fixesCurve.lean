-- Prove2me | Theorems.hex_46.hex_f4.Thm_GlobalTheory_CompRat_AnyLevel_permutes_id_of_fixesCurve
-- name    : GlobalTheory.CompRat.AnyLevel.permutes_id_of_fixesCurve
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:34:55.440143+00:00
-- url     : https://prove2.me/theorems/46f4faa4-6a98-5cf0-9172-e67baa590ee8
-- title:
--   Any Level: permutes id of fixes Curve
-- statement:
--   The Any Level construction uses the permutes id of fixes Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/PeriodSpacesFixedByCmCurveTorsionFixingAutomorph.lean#L54-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/PeriodSpacesFixedByCmCurveTorsionFixingAutomorph.lean#L54-L67

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_1a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PermutesPeriodSpacesIdOfFixesCmCurveTorsion
import Definitions.hex_e4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComplexLinearOfPureTypes
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingAtConjugateSplitPointTransportedTwistedStatement
import Definitions.hex_03.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPeriodSpacePermOfComplexAutStatement
import Definitions.hex_25.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPeriodAnyLevelStatement
import Definitions.hex_2f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodSpacesFixedByCmCurveTorsionFixingAutomorph
import Theorems.hex_90.hex_70.Thm_GlobalTheory_CompRat_permutes_id_of_fixesCurve
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.AnyLevel

theorem GlobalTheory.CompRat.AnyLevel.permutes_id_of_fixesCurve : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (F : FamilyUnif Xo σ ty), 1 ≤ D.p + D.q → σ (baseKA l).ρ = H.rt0 → IsTypeFn H D.p D.q ty → (∀ x : KA l, σ x = (x : ℂ)) → (D.p = 0 ∨ D.q = 0 ∨ (3 ≤ D.p + D.q ∧ (∃ D₁ : Datum H, D₁.p = 1 ∧ D₁.q = 0))) → ∀ τ : ℂ ≃+* ℂ, (∀ x : KA l, τ (x : ℂ) = x) → FixesCurve H τ l.M' → ConjugationPermutesPeriods F τ id := by sorry
