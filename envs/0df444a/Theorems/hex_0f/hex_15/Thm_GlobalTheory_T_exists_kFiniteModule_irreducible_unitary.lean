-- Prove2me | Theorems.hex_0f.hex_15.Thm_GlobalTheory_T_exists_kFiniteModule_irreducible_unitary
-- name    : GlobalTheory.T.exists_kFiniteModule_irreducible_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:04:36.108114+00:00
-- url     : https://prove2.me/theorems/0f15cb2e-2a53-59f6-a58e-bf39f69b5d58
-- title:
--   T: exists k Finite Module irreducible unitary
-- statement:
--   The T construction uses the exists k Finite Module irreducible unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKFiniteModuleIrreducibleUnitaryStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKFiniteModuleIrreducibleUnitaryStatement.lean#L14-L15

import Mathlib
import Definitions.hex_75.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKFiniteModuleIrreducibleUnitary
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_75.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKFiniteModuleIrreducibleUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HolDS
open Formalism.REAL (GlRel IsUnitary IsWeight KHighest root Jm inG)
open Formalism.QuantumDeterminants (lowK IsHCParam)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset IsKFin IsKTypeOf IsKStableOn IsDS lowKSub vNormSq)
open CompanionTheory.D.DSIC (KRel KUnit KStab IsSmMod)
open CompanionTheory.D.LK (IsKMod IsMin)
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_kFiniteModule_irreducible_unitary : CompanionTheory.D.LK.KModExists := by sorry
