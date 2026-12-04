-- Prove2me | Theorems.hex_11.hex_1f.Thm_GlobalTheory_UnipRead_inX_apply
-- name    : GlobalTheory.UnipRead.inX_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:00:32.536986+00:00
-- url     : https://prove2.me/theorems/111fdb22-01ee-5390-89b7-bf903fc8ba7b
-- title:
--   Unip Read: in X apply
-- statement:
--   The Unip Read construction uses the in X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemN1IffLocalHom.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemN1IffLocalHom.lean#L37-L40

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_10.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemN1IffLocalHom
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
open GlobalTheory GlobalTheory.UnipRead
variable {E : Type} [Field E] {M c : ℕ}

theorem GlobalTheory.UnipRead.inX_apply (y : Fin M → E) (l : Fin (M + c)) :
    Loc.inX E M c y l = if h : l.1 < M then y ⟨l.1, h⟩ else 0 := by sorry
