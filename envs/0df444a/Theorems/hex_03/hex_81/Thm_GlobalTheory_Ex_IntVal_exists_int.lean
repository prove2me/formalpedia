-- Prove2me | Theorems.hex_03.hex_81.Thm_GlobalTheory_Ex_IntVal_exists_int
-- name    : GlobalTheory.Ex.IntVal.exists_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:05:35.722473+00:00
-- url     : https://prove2.me/theorems/03815462-3254-55dd-a0b2-ae78a1d099ae
-- title:
--   Int Val: exists int
-- statement:
--   The Int Val construction uses the exists int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L90-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L90-L110

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.IntVal

theorem GlobalTheory.Ex.IntVal.exists_int {C : Type} [NormedField C] (N : NumD C) (hθ : ∀ x y u, ‖(N.θ x y u : C)‖ = 1)
    (hσ : ∀ x, ‖(N.σ x : C)‖ = 1) (hth : ∀ x, ‖N.th x‖ ≤ 1)
    (hψ : Filter.Tendsto (fun χ => ‖(N.ψ χ : C)‖) Filter.cofinite (nhds 0)) : ∃ q, N.Int q := by sorry
