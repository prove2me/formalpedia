-- Prove2me | Theorems.hex_2f.hex_3b.Thm_GlobalTheory_CompanionTheory_Jp_RhoSplit_mem_level_square_congruence_iff
-- name    : GlobalTheory.CompanionTheory.Jp.RhoSplit.mem_level_square_congruence_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:24:12.984673+00:00
-- url     : https://prove2.me/theorems/2f3b456e-7c97-5a67-8c39-2a5cde439f20
-- title:
--   Rho Split: mem level square congruence iff
-- statement:
--   The Rho Split construction uses the mem level square congruence iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectiveReductionMaximalCompact.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectiveReductionMaximalCompact.lean#L35-L49

import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KvFintype
import Definitions.hex_a0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveLocalUnitaryToGLStatement
import Definitions.hex_76.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMaximalCompactIffIntegralImageStatement
import Definitions.hex_19.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveReductionMaximalCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.Jp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.RhoSplit

theorem GlobalTheory.CompanionTheory.Jp.RhoSplit.mem_level_square_congruence_iff {O : Type} [CommRing O] [IsLocalRing O] {n : ℕ} (ϖ : O) (κ : GL (Ix n) O) :
    κ ∈ Gam2 (n := n) ϖ ↔
      ∀ i j, κ.1 i j - (1 : Matrix (Ix n) (Ix n) O) i j ∈ Ideal.span {ϖ ^ 2} := by sorry
