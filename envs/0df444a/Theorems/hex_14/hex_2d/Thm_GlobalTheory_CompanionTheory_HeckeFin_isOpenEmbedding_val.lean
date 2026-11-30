-- Prove2me | Theorems.hex_14.hex_2d.Thm_GlobalTheory_CompanionTheory_HeckeFin_isOpenEmbedding_val
-- name    : GlobalTheory.CompanionTheory.HeckeFin.isOpenEmbedding_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:00:42.51197+00:00
-- url     : https://prove2.me/theorems/142dae4e-d924-53ac-85d0-78d988b80ad3
-- title:
--   Hecke Fin: is Open Embedding val
-- statement:
--   The Hecke Fin construction uses the is Open Embedding val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenEmbeddingVal.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenEmbeddingVal.lean#L19-L21

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenEmbeddingVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeFin
variable (L : Type) [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.HeckeFin.isOpenEmbedding_val :
    IsOpenEmbedding (Units.val : (InfiniteAdeleRing L)ˣ → InfiniteAdeleRing L) := by sorry
