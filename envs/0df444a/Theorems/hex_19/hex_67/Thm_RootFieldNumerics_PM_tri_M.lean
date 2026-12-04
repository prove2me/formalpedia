-- Prove2me | Theorems.hex_19.hex_67.Thm_RootFieldNumerics_PM_tri_M
-- name    : RootFieldNumerics.PM.tri_M
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:00.401545+00:00
-- url     : https://prove2.me/theorems/19673f92-412f-57d6-826c-843f76f9256e
-- title:
--   PM: tri M
-- statement:
--   The PM construction uses the tri M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L95-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L95-L125

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open NumberField Filter Topology Matrix
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.PM

theorem RootFieldNumerics.PM.tri_M {p q : ℕ} {M M' : Matrix (Fin p) (Fin (p + q)) ℂ} {g g' T : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hM : ∀ a b, (M * g) a b = if (b : ℕ) = q + a then 1 else 0)
    (hM' : ∀ a b, (M' * g') a b = if (b : ℕ) = q + a then 1 else 0) (hg' : IsUnit g'.det)
    (hT : T.BlockTriangular id) (hd : IsUnit T.det) (e : g' = g * T) :
    ∃ U : Matrix (Fin p) (Fin p) ℂ, U.BlockTriangular id ∧ IsUnit U.det ∧ M = U * M' := by sorry
