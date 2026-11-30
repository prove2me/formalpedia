-- Prove2me | Theorems.hex_19.hex_5e.Thm_GlobalTheory_MaxCusp_isHerm_embH
-- name    : GlobalTheory.MaxCusp.isHerm_embH
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:56:17.650337+00:00
-- url     : https://prove2.me/theorems/195ea073-3069-584c-b091-aa3305072393
-- title:
--   Max Cusp: is Herm emb H
-- statement:
--   The Max Cusp construction uses the is Herm emb H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsHermOfMemLZ.lean#L293-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsHermOfMemLZ.lean#L293-L296

import Mathlib
import Definitions.hex_0f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientSupportHolds
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)

theorem GlobalTheory.MaxCusp.isHerm_embH {β : Matrix (Fin d) (Fin d) E} (hβ : ∀ i k, cc (β i k) = β k i) :
    IsHerm (embH X β) := by sorry
