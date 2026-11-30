-- Prove2me | Theorems.hex_2d.hex_98.Thm_GlobalTheory_OddFrame_mdiff_slash
-- name    : GlobalTheory.OddFrame.mdiff_slash
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:25:18.564812+00:00
-- url     : https://prove2.me/theorems/2d98258e-cdd8-46a9-a81b-112a306aeb50
-- title:
--   Odd Frame: mdiff slash
-- statement:
--   The Odd Frame construction uses the mdiff slash property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L36-L38

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.mdiff_slash {f : ℍ → ℂ} (hf : MDiff f) (k : ℤ) (x : SL(2, ℤ)) : MDiff (f ∣[k] x) := by sorry
