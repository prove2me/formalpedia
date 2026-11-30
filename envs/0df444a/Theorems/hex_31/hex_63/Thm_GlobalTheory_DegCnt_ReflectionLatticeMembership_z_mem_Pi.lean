-- Prove2me | Theorems.hex_31.hex_63.Thm_GlobalTheory_DegCnt_ReflectionLatticeMembership_z_mem_Pi
-- name    : GlobalTheory.DegCnt.ReflectionLatticeMembership.z_mem_Pi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:27:20.916797+00:00
-- url     : https://prove2.me/theorems/31639de8-d24e-4a58-a152-6de63aa2816c
-- title:
--   Reflection Lattice Membership: z mem Pi
-- statement:
--   The Reflection Lattice Membership construction uses the z mem Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ReferenceLatticeMemOfMemInnerSpan.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ReferenceLatticeMemOfMemInnerSpan.lean#L36-L38

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_74.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReferenceLatticeMemOfMemInnerSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open Formalism.HermitianLatticeCounting.P
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.ReflectionLatticeMembership
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} (N : NF H r)

theorem GlobalTheory.DegCnt.ReflectionLatticeMembership.z_mem_Pi [FiniteDimensional K V] : N.F.z ∈ N.Pi := by sorry
