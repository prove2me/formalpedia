-- Prove2me | Theorems.hex_2c.hex_9f.Thm_GlobalTheory_LocArith_norm_of_v_eq
-- name    : GlobalTheory.LocArith.norm_of_v_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:55:30.782344+00:00
-- url     : https://prove2.me/theorems/2c9f5e7b-be44-55f9-b212-9bc5905d6738
-- title:
--   Loc Arith: norm of v eq
-- statement:
--   The Loc Arith construction uses the norm of v eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormEqOneOfVEqZero.lean#L37-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormEqOneOfVEqZero.lean#L37-L88

import Mathlib
import Definitions.hex_35.hex_72.Def_Formalism_LocalToGlobal_LocalInduction_BridgeInd
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEqOneOfVEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.LocArith
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LocArith.norm_of_v_eq (P : LocPrime l) (LL : FinExt l) (x : ↥LL.1) (r : ℚ)
    (hx : P.v LL x = ((r : ℚ) : WithTop ℚ)) :
    ‖((x : ↥LL.1) : Om l)‖ = (l : ℝ) ^ (-(r : ℝ)) := by sorry
