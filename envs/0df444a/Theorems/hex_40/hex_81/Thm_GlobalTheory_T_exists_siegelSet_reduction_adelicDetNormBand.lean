-- Prove2me | Theorems.hex_40.hex_81.Thm_GlobalTheory_T_exists_siegelSet_reduction_adelicDetNormBand
-- name    : GlobalTheory.T.exists_siegelSet_reduction_adelicDetNormBand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:27:15.454543+00:00
-- url     : https://prove2.me/theorems/408137b5-597b-4240-841f-62a2dd88188c
-- title:
--   T: exists siegel Set reduction adelic Det Norm Band
-- statement:
--   The T construction uses the exists siegel Set reduction adelic Det Norm Band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelSetReductionAdelicDetNormBandStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelSetReductionAdelicDetNormBandStatement.lean#L8-L9

import Mathlib
import Definitions.hex_84.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetReductionAdelicDetNormBand
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_67.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetReductionAdelicDetNormBandStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_siegelSet_reduction_adelicDetNormBand : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ), ∃ Ω : Set (GA E a), IsCompact Ω ∧ Ω ⊆ ((adelicBorel : Subgroup (GA E a)) : Set (GA E a)) ∧ ∃ t c₁ c₂ : ℝ, 0 < t ∧ 0 < c₁ ∧ ∀ g ∈ band E a, ∃ γ : GL (Fin a) E, ∃ b ∈ Ω, ∃ (r : Fin a → ℝ) (hr : ∀ i, 0 < r i), (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) ∧ c₁ ≤ ∏ i, r i ∧ ∏ i, r i ≤ c₂ ∧ ∃ k ∈ (maxCompact : Subgroup (GA E a)), ratGL E a γ * g = b * diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) * k := by sorry
