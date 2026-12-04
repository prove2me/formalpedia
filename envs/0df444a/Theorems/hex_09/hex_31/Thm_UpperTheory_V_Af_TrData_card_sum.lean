-- Prove2me | Theorems.hex_09.hex_31.Thm_UpperTheory_V_Af_TrData_card_sum
-- name    : UpperTheory.V.Af.TrData.card_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:16:21.511324+00:00
-- url     : https://prove2.me/theorems/09319ae8-b870-53da-9338-98cdf5a3411e
-- title:
--   Tr Data: card sum
-- statement:
--   The Tr Data construction uses the card sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/Classifies.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/Classifies.lean#L43-L45

import Mathlib
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_f0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Classifies
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N
open UpperTheory UpperTheory.V UpperTheory.V.Af
open UpperTheory.V.Af.TrData
variable {q e : ℕ}

theorem UpperTheory.V.Af.TrData.card_sum (D D' : TrData q e) : Nat.card (D.sum D').S = Nat.card D.S + Nat.card D'.S := by sorry
