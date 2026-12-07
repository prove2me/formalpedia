-- Prove2me | Theorems.hex_12.hex_4f.Thm_GlobalTheory_HdStep_proj_comm
-- name    : GlobalTheory.HdStep.proj_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:38:28.098422+00:00
-- url     : https://prove2.me/theorems/124ff80c-43dd-50c3-bae6-0879c80df136
-- title:
--   Hd Step: proj comm
-- statement:
--   The Hd Step construction uses the proj comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordReachingIrreducibleKModuleReachesHighestWeig.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordReachingIrreducibleKModuleReachesHighestWeig.lean#L17-L25

import Mathlib
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_eb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactRaisingWordMemSpanHigherWordsStatement
import Definitions.hex_cf.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeightWordApplyWeightVectorStatement
import Definitions.hex_6d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordReachingIrreducibleKModuleReachesHighestWeig
import Theorems.hex_61.hex_d8.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_proj_comm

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
open GlobalTheory GlobalTheory.HdStep

theorem GlobalTheory.HdStep.proj_comm {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {E : Fin n → Fin n → Module.End ℂ V} (hU : KUnit ε E) (L : Submodule ℂ V) [L.HasOrthogonalProjection]
    (hL : KStab ε E L) (a b : Fin n) (hab : ε a = ε b) (y : V) :
    L.starProjection (E a b y) = E a b (L.starProjection y) := by sorry
