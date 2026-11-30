-- Prove2me | Theorems.hex_14.hex_12.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_tw_tw
-- name    : GlobalTheory.CompanionTheory.LeibOrd.giso_tw_tw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:55:31.384844+00:00
-- url     : https://prove2.me/theorems/1412625a-d0b6-5836-b195-43220acdff66
-- title:
--   Leib Ord: giso tw tw
-- statement:
--   The Leib Ord construction uses the giso tw tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistTwistAdd.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistTwistAdd.lean#L15-L21

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_04.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistTwistAdd
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd

theorem GlobalTheory.CompanionTheory.LeibOrd.giso_tw_tw : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) (A : GRep k n) (s s' : ℝ), GIso ((A.tw s).tw s') (A.tw (s + s')) := by sorry
