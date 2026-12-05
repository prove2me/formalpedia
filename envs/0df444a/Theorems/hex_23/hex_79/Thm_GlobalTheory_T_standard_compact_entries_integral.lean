-- Prove2me | Theorems.hex_23.hex_79.Thm_GlobalTheory_T_standard_compact_entries_integral
-- name    : GlobalTheory.T.standard_compact_entries_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:36:14.76532+00:00
-- url     : https://prove2.me/theorems/237958c4-d5c6-5527-a648-2e998d3458f5
-- title:
--   T: standard compact entries integral
-- statement:
--   The T construction uses the standard compact entries integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardCompactEntriesIntegralStatement.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardCompactEntriesIntegralStatement.lean#L13-L15

import Mathlib
import Definitions.hex_1f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegral
import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
import Definitions.hex_ac.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.standard_compact_entries_integral : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (Y : Spc F E n) (B : Base F E) (b : GL (Fin n ⊕ Fin n) E) (K : Subgroup (G2 σ Y)),
    IsStdK (σ := σ) (Y := Y) B b K → ∀ k ∈ K, ∀ (v : Pl F) (i j : Fin n ⊕ Fin n), absFin F v (compFin F E v (inFrame b k i j)) ≤ 1 := by sorry
