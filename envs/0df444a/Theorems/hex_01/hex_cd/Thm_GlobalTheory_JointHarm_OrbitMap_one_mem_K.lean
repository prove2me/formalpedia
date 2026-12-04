-- Prove2me | Theorems.hex_01.hex_cd.Thm_GlobalTheory_JointHarm_OrbitMap_one_mem_K
-- name    : GlobalTheory.JointHarm.OrbitMap.one_mem_K
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:57:49.722208+00:00
-- url     : https://prove2.me/theorems/01cd5997-18ba-5c62-bf5f-00d31c6d58dd
-- title:
--   Orbit Map: one mem K
-- statement:
--   The Orbit Map construction uses the one mem K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightVectorTransfer.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightVectorTransfer.lean#L16-L17

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_9b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestWeightMatrixCoefficientDependsOnWeight
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLinearMapOfGram
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestWeightVectorTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.JointHarm
open scoped Classical
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.OrbitMap
variable {ι : Type} {n : ℕ}

theorem GlobalTheory.JointHarm.OrbitMap.one_mem_K (ε : Fin n → Bool) : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Formalism.REAL.Kset ε := by sorry
