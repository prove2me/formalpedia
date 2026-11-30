-- Prove2me | Theorems.hex_26.hex_1e.Thm_GlobalTheory_CoverRadiiEq_hform_eq_dot
-- name    : GlobalTheory.CoverRadiiEq.hform_eq_dot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:21:55.936651+00:00
-- url     : https://prove2.me/theorems/261e4c14-da17-4d8f-b6f1-4bacc5b565d1
-- title:
--   Cover Radii Eq: hform eq dot
-- statement:
--   The Cover Radii Eq construction uses the hform eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoveringRadiiIff.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoveringRadiiIff.lean#L17-L20

import Mathlib
import Definitions.hex_8c.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CoveringRadii
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.CoverRadiiEq
open Formalism.MainNotions.S GlobalTheory.Count
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.CoverRadiiEq.hform_eq_dot (s : A →+* A) (M : Matrix (Fin n) (Fin n) A) (u u' : Fin n → A) :
    Formalism.UG.hform s M u u' = (fun i => s (u i)) ⬝ᵥ (M *ᵥ u') := by sorry
