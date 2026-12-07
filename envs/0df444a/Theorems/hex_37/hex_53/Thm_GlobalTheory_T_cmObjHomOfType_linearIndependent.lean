-- Prove2me | Theorems.hex_37.hex_53.Thm_GlobalTheory_T_cmObjHomOfType_linearIndependent
-- name    : GlobalTheory.T.cmObjHomOfType_linearIndependent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:34:55.765498+00:00
-- url     : https://prove2.me/theorems/37537769-6e96-55e1-bbf2-8708eaba0419
-- title:
--   T: cm Obj Hom Of Type linear Independent
-- statement:
--   The T construction uses the cm Obj Hom Of Type linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmObjHomOfTypeLinearIndependentStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmObjHomOfTypeLinearIndependentStatement.lean#L9-L11

import Mathlib
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmObjHomOfTypeLinearIndependent
import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_ec.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmObjHomOfTypeLinearIndependentStatement
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cmObjHomOfType_linearIndependent : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p q : ℕ) (X : CMObj H K ρ σ₁ p q)
    (x : Fin p → 𝓞 E), ∏ a, ((X.A true).t.act.act (x a) ≫ GlobalTheory.FlatCM.phiP X a) = 1 → x = 0 := by sorry
