-- Prove2me | Theorems.hex_45.hex_3d.Thm_GlobalTheory_T_mem_coboundaries_of_herrPair_coboundary
-- name    : GlobalTheory.T.mem_coboundaries_of_herrPair_coboundary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:27:14.171369+00:00
-- url     : https://prove2.me/theorems/453d6054-25f9-59f2-89f9-3f2622a769a7
-- title:
--   T: mem coboundaries of herr Pair coboundary
-- statement:
--   The T construction uses the mem coboundaries of herr Pair coboundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemCoboundariesOfHerrPairCoboundaryStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemCoboundariesOfHerrPairCoboundaryStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCoboundariesOfHerrPairCoboundary
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCoboundariesOfHerrPairCoboundaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_coboundaries_of_herrPair_coboundary : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) (A : Ob k G) (z : G → Fin A.m → k) (b g : ZMod n → Vc k A.m), Repr F A z b g → (b, g) ∈ herrB (F.D A) → z ∈ cob A := by sorry
