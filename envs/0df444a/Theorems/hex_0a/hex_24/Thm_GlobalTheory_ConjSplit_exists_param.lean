-- Prove2me | Theorems.hex_0a.hex_24.Thm_GlobalTheory_ConjSplit_exists_param
-- name    : GlobalTheory.ConjSplit.exists_param
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:23:35.704166+00:00
-- url     : https://prove2.me/theorems/0a246c08-85ee-50c8-a6e9-054a026ee020
-- title:
--   Conj Split: exists param
-- statement:
--   The Conj Split construction uses the exists param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsConjSplitPointLatticeLinearMap.lean#L63-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsConjSplitPointLatticeLinearMap.lean#L63-L104

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_e2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmEndomorphismCommConjugationStatement
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmCurveHomOfPureTypeVectorStatement
import Definitions.hex_5a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmEllipticCurveHomExistsPureTypeVectorStatement
import Definitions.hex_32.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsConjSplitPointLatticeLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ConjSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ConjSplit.exists_param (C : Curve H) (τ : ℂ ≃+* ℂ) (hτ : τ H.rt0 = H.rt0) (io : C.P.A.left ⟶ C.P.A.left)
    (h : IsGrpPullback C.P.A C.P.A (spMap (τ : ℂ →+* ℂ)) io) :
    ∃ f : ℂ → ℂ, (∀ z w, ∃ a, f (z + w) - (f z + f w) = wC H a) ∧
      (∀ z, ∃ a, f (wC H (0, 1) * z) - wC H (0, 1) * f z = wC H a) ∧
      (∀ z', ∃ z a, f z - z' = wC H a) ∧
      (∀ n s, C.ActsBy τ io n s → ∃ a, f (wC H s / n) - 1 / n = wC H a) ∧
      ∀ z, C.pt z ≫ io = spMap (τ : ℂ →+* ℂ) ≫ C.pt (f z) := by sorry
