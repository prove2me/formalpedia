-- Prove2me | Theorems.hex_08.hex_6a.Thm_GroundTheory_Automorphic_CuspidalSpectrum_commute_altPoint
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.commute_altPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:28.142651+00:00
-- url     : https://prove2.me/theorems/086aecca-f58a-53b7-bb67-ae4ec09f8813
-- title:
--   Cuspidal Spectrum: commute alt Point
-- statement:
--   The Cuspidal Spectrum construction uses the commute alt Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L94-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L94-L100

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.commute_altPoint {Z : ArchMatrix K n} {k : ℕ} {Y : Fin k → ArchMatrix K n}
    (h : ∀ i, Commute Z (Y i)) (ε : Fin k → Bool) : Commute Z (altPoint Y ε) := by sorry
