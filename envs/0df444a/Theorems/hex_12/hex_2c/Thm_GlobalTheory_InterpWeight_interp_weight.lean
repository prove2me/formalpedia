-- Prove2me | Theorems.hex_12.hex_2c.Thm_GlobalTheory_InterpWeight_interp_weight
-- name    : GlobalTheory.InterpWeight.interp_weight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:10:21.304574+00:00
-- url     : https://prove2.me/theorems/122caa8b-006b-535a-b5b4-d3762432e49f
-- title:
--   Interp Weight: interp weight
-- statement:
--   The Interp Weight construction uses the interp weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/InterpWeight.lean#L103-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/InterpWeight.lean#L103-L131

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_6b.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfB
import Definitions.hex_59.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetFderivNeZeroOrbit
import Definitions.hex_aa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnOfCharts
import Definitions.hex_2c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_WeightContDiffOn
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableIndicatorOfContOn
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralLtTopOfCutoff
import Definitions.hex_5f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KronHolPsiOf
import Definitions.hex_7d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_InterpWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.InterpWeight
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.InterpWeight.interp_weight : (NfacRmulStatement (E := E) ∧ NfacLactStatement (E := E) ∧ PnormInvStatement (E := E)) → PoinStatement (E := E) → ExtFStatement (E := E) → MeasInvStatement (E := E) → VanishAtSStatement (E := E) → KapGGStatement (E := E) →
    ∀ (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r), PropDisc X →
    (∃ bb m : ℝ, 4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < bb ∧ bb < m ∧
      ∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
        m * leviRh X x0 z ξ ≤ leviO X x0 (phla X G) z ξ - leviDens X x0 z ξ -
          (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ) →
    (∃ η : ℝ, 0 < η ∧ ∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      2 * η * leviO X x0 (phla X Xa.L) z ξ ≤ leviO X x0 (phla X G) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ) →
    (∀ P, X.IsBddSec G P → P ∈ X.SS G) →
    ∀ v : Fin Fl.δ → ℂ, ∃ F ∈ X.SSgt G 0, ∀ j, F (Fl.xs j) = v j := by sorry
