-- Prove2me | Theorems.hex_43.hex_e2.Thm_GlobalTheory_CompanionTheory_CTFin_CapRes_lie_mem
-- name    : GlobalTheory.CompanionTheory.CTFin.CapRes.lie_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:20:10.192613+00:00
-- url     : https://prove2.me/theorems/43e2f2de-d42f-5aad-9aad-2dfcf7763a9c
-- title:
--   Cap Res: lie mem
-- statement:
--   The Cap Res construction uses the lie mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliAuxiliaryStatement.lean#L115-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliAuxiliaryStatement.lean#L115-L117

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_db.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliAuxiliaryStatement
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapRes
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b n : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.CapRes.lie_mem (e : Fin a ⊕ Fin b ≃ Fin n) (X : Lie E a) :
    ((lie E a X, lie E n (blockL e X)) : Module.End ℂ (Sm E a) × Module.End ℂ (Sm E n)) ∈ relAlg e := by sorry
