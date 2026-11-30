-- Prove2me | Theorems.hex_17.hex_75.Thm_GlobalTheory_CompanionTheory_MirPair_ConjEv_absPow_succ_val
-- name    : GlobalTheory.CompanionTheory.MirPair.ConjEv.absPow_succ_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:01:07.306603+00:00
-- url     : https://prove2.me/theorems/1775273f-ffa2-5756-94d2-3189588b9e63
-- title:
--   Conj Ev: abs Pow succ val
-- statement:
--   The Conj Ev construction uses the abs Pow succ val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPairingConductorShift.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPairingConductorShift.lean#L69-L72

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_f0.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientTranslation
import Definitions.hex_8a.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetIntegralInvMulVec
import Definitions.hex_a6.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorBoundStatement
import Definitions.hex_fa.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.MirPair.ConjEv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.MirPair.ConjEv.absPow_succ_val (s : ℕ) (u : kˣ) :
    ((absPow k ((s + 1 : ℕ) : ℂ) u : ℂˣ) : ℂ) = ((absPow k (s : ℂ) u : ℂˣ) : ℂ) * ((nabs k u : ℝ) : ℂ) := by sorry
