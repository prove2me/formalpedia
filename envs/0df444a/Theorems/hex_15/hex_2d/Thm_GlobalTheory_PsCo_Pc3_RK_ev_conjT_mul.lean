-- Prove2me | Theorems.hex_15.hex_2d.Thm_GlobalTheory_PsCo_Pc3_RK_ev_conjT_mul
-- name    : GlobalTheory.PsCo.Pc3.RK.ev_conjT_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:05:38.627542+00:00
-- url     : https://prove2.me/theorems/152ddba1-6630-56cf-b525-b16e154beae5
-- title:
--   RK: ev conj T mul
-- statement:
--   The RK construction uses the ev conj T mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTMul.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTMul.lean#L29-L40

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_39.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeSumXMulCLe
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTMul
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.RK

theorem GlobalTheory.PsCo.Pc3.RK.ev_conjT_mul {n : ℕ} (A M : Mat n) (P : Poly n) :
    ev (A.conjTranspose * M) P =
      eval (Sum.elim (fun x => A x.1 x.2) (fun x => star (A x.1 x.2))) (map (ev M) (TT n P)) := by sorry
