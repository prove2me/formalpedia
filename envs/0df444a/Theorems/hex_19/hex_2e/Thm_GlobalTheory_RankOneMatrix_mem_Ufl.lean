-- Prove2me | Theorems.hex_19.hex_2e.Thm_GlobalTheory_RankOneMatrix_mem_Ufl
-- name    : GlobalTheory.RankOneMatrix.mem_Ufl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:52:53.69929+00:00
-- url     : https://prove2.me/theorems/192ea88b-cb74-5926-83e3-96fb27c7fc03
-- title:
--   Rank One Matrix: mem Ufl
-- statement:
--   The Rank One Matrix construction uses the mem Ufl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemR1IffLocalHom.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemR1IffLocalHom.lean#L22-L25

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_3b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemR1IffLocalHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
open GlobalTheory GlobalTheory.RankOneMatrix
variable {E : Type} [Field E] {M c : ℕ}

theorem GlobalTheory.RankOneMatrix.mem_Ufl {v : Sp E (M + c)} {i : ℕ} :
    v ∈ Loc.Ufl E M c i ↔ ∀ l : Fin (M + c), M + i ≤ l.val → v l = 0 := by sorry
