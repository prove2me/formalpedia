-- Prove2me | Theorems.hex_46.hex_e5.Thm_GroundTheory_BlockD_SatakeBound_isCosetRep_reps
-- name    : GroundTheory.BlockD.SatakeBound.isCosetRep_reps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:47:06.111154+00:00
-- url     : https://prove2.me/theorems/46e54c18-32c2-50b8-96dc-8ab1f8514615
-- title:
--   Satake Bound: is Coset Rep reps
-- statement:
--   The Satake Bound construction uses the is Coset Rep reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L146-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L146-L178

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.BlockD.SatakeBound.isCosetRep_reps {r : ℕ} (hr : r ≤ n) :
    IsCosetRep (integralGL F n : Set (GL (Fin n) F)) (torusPow F n (lamS (initSeg hr))) (reps F n r) := by sorry
