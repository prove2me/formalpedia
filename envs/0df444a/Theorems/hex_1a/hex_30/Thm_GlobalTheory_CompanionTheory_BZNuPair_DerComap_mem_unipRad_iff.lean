-- Prove2me | Theorems.hex_1a.hex_30.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_mem_unipRad_iff
-- name    : GlobalTheory.CompanionTheory.BZNuPair.DerComap.mem_unipRad_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:25:58.674832+00:00
-- url     : https://prove2.me/theorems/1a30a2bb-2162-5ca7-822b-af8b017630e2
-- title:
--   Der Comap: mem unip Rad iff
-- statement:
--   The Der Comap construction uses the mem unip Rad iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerKernelPullbackJacquet.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerKernelPullbackJacquet.lean#L37-L47

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_e2.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.CompanionTheory.BZNuPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.DerComap
variable {k : Type} [Field k] {N : ℕ} (d : Fin 2 → ℕ) (h : ∑ a, d a = N)

theorem GlobalTheory.CompanionTheory.BZNuPair.DerComap.mem_unipRad_iff {g : GL (Fin N) k} :
    g ∈ unipRad k (stdBlocks d h) ↔
      ∀ i j : Fin N, ¬ ((i : ℕ) < d 0 ∧ d 0 ≤ (j : ℕ)) →
        (g : Matrix (Fin N) (Fin N) k) i j = (1 : Matrix (Fin N) (Fin N) k) i j := by sorry
