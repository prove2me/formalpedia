-- Prove2me | Theorems.hex_0d.hex_3b.Thm_GlobalTheory_CentSep_centralizer_toSubmodule
-- name    : GlobalTheory.CentSep.centralizer_toSubmodule
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:42:23.753143+00:00
-- url     : https://prove2.me/theorems/0d3b4db1-26d5-5f5f-910a-11379fe5869d
-- title:
--   Cent Sep: centralizer to Submodule
-- statement:
--   The Cent Sep construction uses the centralizer to Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyLeBaseChange.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyLeBaseChange.lean#L25-L29

import Mathlib
import Definitions.hex_6a.hex_57.Def_GroundTheory_Brauer_Degree
import Definitions.hex_20.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerEqOfIsBaseChangeFamily
import Definitions.hex_0e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommuteStatement
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial TensorProduct
open GlobalTheory GlobalTheory.CentSep

theorem GlobalTheory.CentSep.centralizer_toSubmodule {K S : Type} [Field K] [Ring S] [Algebra K S] (g : S) :
    Subalgebra.toSubmodule (Subalgebra.centralizer K ({g} : Set S)) =
      LinearMap.ker (LinearMap.mulLeft K g - LinearMap.mulRight K g) := by sorry
