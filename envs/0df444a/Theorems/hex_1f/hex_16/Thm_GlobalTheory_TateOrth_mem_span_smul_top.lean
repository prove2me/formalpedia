-- Prove2me | Theorems.hex_1f.hex_16.Thm_GlobalTheory_TateOrth_mem_span_smul_top
-- name    : GlobalTheory.TateOrth.mem_span_smul_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:58:10.007783+00:00
-- url     : https://prove2.me/theorems/1f16f37e-155d-5496-b90b-c79419816574
-- title:
--   Tate Orth: mem span smul top
-- statement:
--   The Tate Orth construction uses the mem span smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeDualPairingCyclotomic.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeDualPairingCyclotomic.lean#L22-L27

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_29.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerateStatement
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionCocycleUniformizerPowSmulMemStatement
import Definitions.hex_d8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTorsionCocycleFiniteLevelLiftStatement
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLatticeCocyclesModUniformizerPowStatement
import Definitions.hex_68.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitCocycleOfCompatibleModPowStatement
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatibleSeqOfFiniteNonemptyStatement
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDualPairingCyclotomic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.TateOrth
variable {G : Type} [Group G] {LL : Type} [Field LL] {O : Type} [CommRing O] [Algebra O LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  {ρ : Representation LL G V}

theorem GlobalTheory.TateOrth.mem_span_smul_top (L : Lattice (O := O) ρ) (a : O) (x : ↥L.T) :
    x ∈ (Ideal.span {a} • ⊤ : Submodule O ↥L.T) ↔ ∃ y : ↥L.T, x = a • y := by sorry
