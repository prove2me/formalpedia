-- Prove2me | Theorems.hex_03.hex_d8.Thm_GlobalTheory_ConstHT_level_span
-- name    : GlobalTheory.ConstHT.level_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:34:06.158674+00:00
-- url     : https://prove2.me/theorems/03d8adf4-fa92-56d6-b42c-5fae0d38130e
-- title:
--   Const HT: level span
-- statement:
--   The Const HT construction uses the level span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantPDivGroupOmegaTrivialHodgeTateBasis.lean#L88-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantPDivGroupOmegaTrivialHodgeTateBasis.lean#L88-L134

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantPDivGroupOmegaTrivialHodgeTateBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstHT
open GlobalTheory.PDivLat

theorem GlobalTheory.ConstHT.level_span (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (O : Type) [CommRing O] [IsDomain O] [Algebra O C] [IsIntegrallyClosedIn O C]
    (G : PDivGroup p O) (hG : IsConst G) (h : ℕ) (b : Module.Basis (Fin h) ℤ_[p] G.Tate) (n : ℕ)
    (w : Cot O (G.dual.A n)) : ∃ c : Fin h → O, ∑ i, c i • (hodgeTate G (b i)).1 n = w := by sorry
