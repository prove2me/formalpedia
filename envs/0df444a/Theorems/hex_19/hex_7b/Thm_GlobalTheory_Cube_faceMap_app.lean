-- Prove2me | Theorems.hex_19.hex_7b.Thm_GlobalTheory_Cube_faceMap_app
-- name    : GlobalTheory.Cube.faceMap_app
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T12:02:52.134784+00:00
-- url     : https://prove2.me/theorems/197be093-f597-5ee4-9a13-00280c7001a8
-- title:
--   Cube: face Map app
-- statement:
--   The Cube construction uses the face Map app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CubeComplexAcyclicIffQuasiIsoCechAug.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CubeComplexAcyclicIffQuasiIsoCechAug.lean#L44-L45

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
import Definitions.hex_da.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexAcyclicIffQuasiIsoCechAug
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits HomologicalComplex
universe v u
open GlobalTheory
open GlobalTheory.Cube
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {R : Type u} [Ring R]
variable (e : κ ↪o ι) (i : ι)

theorem GlobalTheory.Cube.faceMap_app (A : Cube.{v} ι R) (s : Finset κ) :
    ((faceMap e i A).app s).hom = res A (Finset.subset_insert i (s.map e.toEmbedding)) := by sorry
