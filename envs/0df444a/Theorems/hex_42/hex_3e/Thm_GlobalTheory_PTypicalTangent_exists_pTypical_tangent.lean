-- Prove2me | Theorems.hex_42.hex_3e.Thm_GlobalTheory_PTypicalTangent_exists_pTypical_tangent
-- name    : GlobalTheory.PTypicalTangent.exists_pTypical_tangent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:12:30.376695+00:00
-- url     : https://prove2.me/theorems/423e9836-941f-5b00-bafd-44a1cd855b2f
-- title:
--   PTypical Tangent: exists p Typical tangent
-- statement:
--   The PTypical Tangent construction uses the exists p Typical tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean#L222-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean#L222-L281

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}

theorem GlobalTheory.PTypicalTangent.exists_pTypical_tangent :
    (∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
      p.Prime → v (p : C) = 1 → ∀ (d : ℕ) (G : LogFGL v d) (u : Fin d → C),
      (∀ a, IsIntV v (u a)) →
      ∃ γ : Fin d → PowerSeries C, IsCurve v γ ∧ G.IsPTypical p γ ∧ tangent γ = u) := by sorry
