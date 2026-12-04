-- Prove2me | Theorems.hex_2a.hex_f5.Thm_GlobalTheory_colRoots_mem_of_mem_divs
-- name    : GlobalTheory.colRoots_mem_of_mem_divs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:25.30199+00:00
-- url     : https://prove2.me/theorems/2af58ea0-ce64-5f9d-867e-1223b7c27811
-- title:
--   Global Theory: col Roots mem of mem divs
-- statement:
--   The Global Theory construction uses the col Roots mem of mem divs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ColRootsExistsPrimitiveRoots.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ColRootsExistsPrimitiveRoots.lean#L10-L15

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_d7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsPrimitiveRootOfAddCharNeOne
import Definitions.hex_fb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsPrimitiveRootOfInjectiveCharacter
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ColRootsExistsPrimitiveRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.colRoots_mem_of_mem_divs {A : Type} [CommRing A] [IsDedekindDomain A] {a : A}
    {P : HeightOneSpectrum A} (h : P ∈ divs a) : a ∈ P.asIdeal := by sorry
