-- Prove2me | Theorems.hex_1f.hex_b4.Thm_GlobalTheory_HoweR_SecondQuad_qop_eq
-- name    : GlobalTheory.HoweR.SecondQuad.qop_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:53:27.476704+00:00
-- url     : https://prove2.me/theorems/1fb496fc-8590-5422-8f25-83c445c4344d
-- title:
--   Second Quad: qop eq
-- statement:
--   The Second Quad construction uses the qop eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockSecondActionQuadraticIdentityModCoinvariants.lean#L130-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockSecondActionQuadraticIdentityModCoinvariants.lean#L130-L147

import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSecondActionQuadraticIdentityModCoinvariants
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
noncomputable section
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.SecondQuad
variable {P Q R S : ℕ}
variable {P Q R S : ℕ}

theorem GlobalTheory.HoweR.SecondQuad.qop_eq (x : ℂ) (c e : Ix R S) :
    qop (units (fockAct2 P Q R S)) (x + (Fintype.card (Ix R S) : ℂ) / 2)
        ((Fintype.card (Ix P Q) : ℂ) ^ 2 / 4 - (x + (Fintype.card (Ix R S) : ℂ) / 2) * ((Fintype.card (Ix P Q) : ℂ) / 2)) c e =
      ∑ a, ∑ b, (fockAct1 P Q R S (Eab b a) - (x * (Eab b a).trace) • (1 : Module.End ℂ (Pol P Q R S))) *
        (raiB (a, c) * lowB (b, e)) := by sorry
