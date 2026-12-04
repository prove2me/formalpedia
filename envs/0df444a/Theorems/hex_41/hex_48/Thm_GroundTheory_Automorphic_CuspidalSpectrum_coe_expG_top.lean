-- Prove2me | Theorems.hex_41.hex_48.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_expG_top
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.coe_expG_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:58.094148+00:00
-- url     : https://prove2.me/theorems/41486a4f-a7b6-5e68-a83a-b29c033b506e
-- title:
--   Cuspidal Spectrum: coe exp G top
-- statement:
--   The Cuspidal Spectrum construction uses the coe exp G top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L37-L39

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.coe_expG_top (Y : ArchMatrix K n) :
    ((((isExpLieAlgebra K n).expG ⟨Y, Submodule.mem_top⟩ : archGroup K n) : (ArchMatrix K n)ˣ) :
      ArchMatrix K n) = NormedSpace.exp Y := by sorry
