-- Prove2me | Theorems.hex_44.hex_c0.Thm_GlobalTheory_HenQ_Regroup_fac_inert
-- name    : GlobalTheory.HenQ.Regroup.fac_inert
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:04:44.382043+00:00
-- url     : https://prove2.me/theorems/44c0052f-71cc-5757-8542-5fcd8ab5c564
-- title:
--   Regroup: fac inert
-- statement:
--   The Regroup construction uses the fac inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L305-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L305-L320

import Mathlib
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField

theorem GlobalTheory.HenQ.Regroup.fac_inert (B' : Multiset ℂ) (X : ℂ) :
    (Multiset.map (fun (b : ℂ) ↦ ((1 : ℂ) - b * X)⁻¹) (B' + Multiset.map Neg.neg B')).prod =
      (Multiset.map (fun (b : ℂ) ↦ ((1 : ℂ) - b * X ^ (2 : ℕ))⁻¹)
        (Multiset.map (fun (x : ℂ) ↦ x ^ (2 : ℕ)) B')).prod := by sorry
