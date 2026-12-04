-- Prove2me | Theorems.hex_20.hex_a9.Thm_GlobalTheory_T_coeffField_algClosed_in_functionField_of_aut_fix_periods
-- name    : GlobalTheory.T.coeffField_algClosed_in_functionField_of_aut_fix_periods
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:55.673553+00:00
-- url     : https://prove2.me/theorems/20a91335-a66d-525c-9992-181bbe930c38
-- title:
--   T: coeff Field alg Closed in function Field of aut fix periods
-- statement:
--   The T construction uses the coeff Field alg Closed in function Field of aut fix periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CoeffFieldAlgClosedInFunctionFieldOfAutFixPeriodStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CoeffFieldAlgClosedInFunctionFieldOfAutFixPeriodStatement.lean#L9-L10

import Mathlib
import Definitions.hex_97.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoeffFieldAlgClosedInFunctionFieldOfAutFixPeriod
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoeffFieldAlgClosedInFunctionFieldOfAutFixPeriodStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeffField_algClosed_in_functionField_of_aut_fix_periods : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (F : FamilyUnif Xo σ ty), 1 ≤ D.p + D.q → σ (baseKA l).ρ = H.rt0 → IsTypeFn H D.p D.q ty → (∀ x : KA l, σ x = (x : ℂ)) → ∀ c : Coeff l, (∀ τ : ℂ ≃+* ℂ, (∀ x ∈ c.F, τ x = x) → ConjugationPermutesPeriods F τ id) → FnAlgClosed Xo c := by sorry
