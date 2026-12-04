-- Prove2me | Theorems.hex_2e.hex_ba.Thm_GlobalTheory_DepthStages_exists_stage
-- name    : GlobalTheory.DepthStages.exists_stage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:46.53813+00:00
-- url     : https://prove2.me/theorems/2eba61bd-3f1e-5669-97ac-371de4a869f2
-- title:
--   Depth Stages: exists stage
-- statement:
--   The Depth Stages construction uses the exists stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFGLDepthStagesLowA.lean#L49-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFGLDepthStagesLowA.lean#L49-L98

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_5c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_2b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBlocksMulInvIntegralUnitDetStatement
import Definitions.hex_35.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootTrickFinsetCurvesBlockInverseStatement
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RebasedTypicalCurvesIsBasisStatement
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTangentOfTypeStatement
import Definitions.hex_8a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.DepthStages
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}

theorem GlobalTheory.DepthStages.exists_stage [IsAlgClosed C] [CharZero C] {p : ℕ} (hp : p.Prime) (hv : v (p : C) = 1)
    {h : ℕ} {ty : Fin d → ZMod h} {G : LogFGL v d} {γ : Fin d → Fin d → PowerSeries C}
    (hB : IsBasis G p ty γ) (S : ZMod h → Finset (Fin d)) (hS : ∀ i a, a ∈ S i → ty a = i)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (W : ZMod h → Submodule C (Fin d → C))
    (hW : ∀ i, ∃ t : Finset (Fin d → C), t.card ≤ j ∧
      ∀ a ∈ S i, G.lc p (γ a) n ∈ W i ⊔ Submodule.span C (t : Set (Fin d → C))) :
    ∃ (γ' : Fin d → Fin d → PowerSeries C) (D : ZMod h → Finset (Fin d)), IsBasis G p ty γ' ∧
      (∀ i, (D i).card ≤ j) ∧
      (∀ a m (U : Submodule C (Fin d → C)),
        (∀ b, (b = a ∨ (a ∈ S (ty a) ∧ b ∈ S (ty a))) → G.lc p (γ b) m ∈ U) →
          G.lc p (γ' a) m ∈ U) ∧
      (∀ a (U : Submodule C (Fin d → C)),
        (∀ b, (b = a ∨ (a ∈ S (ty a) ∧ b ∈ S (ty a))) → tangent (γ' b) ∈ U) →
          tangent (γ a) ∈ U) ∧
      ∀ a ∈ S (ty a), a ∉ D (ty a) → G.lc p (γ' a) n ∈ W (ty a) := by sorry
