-- Prove2me | Theorems.hex_01.hex_2e.Thm_GroundTheory_Automorphic_CuspidalProjection_continuous_finiteAdeleSingleAdd
-- name    : GroundTheory.Automorphic.CuspidalProjection.continuous_finiteAdeleSingleAdd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:00.355621+00:00
-- url     : https://prove2.me/theorems/012eb4bb-c6c3-5492-8666-6d748e3cf263
-- title:
--   Cuspidal Projection: continuous finite Adele Single Add
-- statement:
--   The Cuspidal Projection construction uses the continuous finite Adele Single Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/ContinuousFiniteAdeleSingleAdd.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/ContinuousFiniteAdeleSingleAdd.lean#L21-L42

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd
import Theorems.hex_6a.hex_b3.Thm_GroundTheory_Global_continuous_finiteAdeleSingleAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Automorphic.CuspidalProjection.continuous_finiteAdeleSingleAdd :
    Continuous (GroundTheory.Global.finiteAdeleSingleAdd (K := K) v) := by sorry
