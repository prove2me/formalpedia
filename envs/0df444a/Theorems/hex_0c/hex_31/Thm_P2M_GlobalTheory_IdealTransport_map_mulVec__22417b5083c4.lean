-- Prove2me | Theorems.hex_0c.hex_31.Thm_P2M_GlobalTheory_IdealTransport_map_mulVec__22417b5083c4
-- name    : P2M_GlobalTheory_IdealTransport_map_mulVec__22417b5083c4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:31.731975+00:00
-- url     : https://prove2.me/theorems/0c3136a8-d525-5f5c-ba2d-badb397ceeaa
-- title:
--   P2 M Global Theory Ideal Transport map mul Vec  22417b5083c4: P2 M Global Theory Ideal Transport map mul Vec  22417b5083c4
-- statement:
--   The P2 M Global Theory Ideal Transport map mul Vec  22417b5083c4 construction uses the P2 M Global Theory Ideal Transport map mul Vec  22417b5083c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SpanImageLeOf.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SpanImageLeOf.lean#L97-L100

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
noncomputable section
open GlobalTheory GlobalTheory.IdealTransport
variable {E E' : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] (e : E ≃+* E')

theorem P2M_GlobalTheory_IdealTransport_map_mulVec__22417b5083c4 {n : ℕ} (A : Matrix (Fin n) (Fin n) E) (v : Fin n → E) :
    (A.map e).mulVec (fun i => e (v i)) = fun i => e (A.mulVec v i) := by sorry

alias «GlobalTheory».«IdealTransport».«map_mulVec'» := P2M_GlobalTheory_IdealTransport_map_mulVec__22417b5083c4
