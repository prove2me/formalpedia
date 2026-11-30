-- Prove2me | Theorems.hex_1e.hex_d2.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_capS_mem
-- name    : GlobalTheory.CompanionTheory.CTFin.CapStable.capS_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:15:45.143446+00:00
-- url     : https://prove2.me/theorems/1ed28c64-cd24-5488-a0ad-477883ac07d5
-- title:
--   Cap Stable: cap S mem
-- statement:
--   The Cap Stable construction uses the cap S mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliConstantTermVanishing.lean#L154-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliConstantTermVanishing.lean#L154-L156

import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapStable
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.CapStable.capS_mem (τ : E →+* ℂ) (u : ℂ) : capS r s τ u ∈ vanAlg E r s := by sorry
