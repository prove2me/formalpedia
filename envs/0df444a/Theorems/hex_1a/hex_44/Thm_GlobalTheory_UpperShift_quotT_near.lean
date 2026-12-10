-- Prove2me | Theorems.hex_1a.hex_44.Thm_GlobalTheory_UpperShift_quotT_near
-- name    : GlobalTheory.UpperShift.quotT_near
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T11:59:21.5845+00:00
-- url     : https://prove2.me/theorems/1a44d1eb-0e4e-5b44-9bb5-40fa48139cd1
-- title:
--   Upper Shift: quot T near
-- statement:
--   The Upper Shift construction uses the quot T near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardIndependentBoundedSectionsShiftedWeightLe.lean#L48-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardIndependentBoundedSectionsShiftedWeightLe.lean#L48-L104

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormQuotientThetaFlatAttainsSupOffCommonZeros
import Definitions.hex_21.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_QuotientNoPositiveMaxOffCommonZeros
import Definitions.hex_b0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsMulNe
import Definitions.hex_cd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIndependentBoundedSectionsShiftedWeightLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.QuotientMax GlobalTheory.QuotNoMax
open scoped ContDiff ENNReal Matrix
open Filter Asymptotics
noncomputable section
open GlobalTheory GlobalTheory.UpperShift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (T : ℕ) (f : Frame X.Ψ r → ℂ)

theorem GlobalTheory.UpperShift.quotT_near (j : Fin Fl.δ)
    (hO : (fun z : V (nd X) => f (cpt X (Fl.xs j) z)) =O[𝓝 0] fun z => ‖z‖ ^ (T + nd X + 7))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝 (0 : V (nd X)),
      cpt X (Fl.xs j) z ∈ X.dom ∧ quotT X Xa Fl T f (cpt X (Fl.xs j) z) < ε := by sorry
