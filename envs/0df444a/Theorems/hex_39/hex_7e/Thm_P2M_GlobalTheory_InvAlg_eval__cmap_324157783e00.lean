-- Prove2me | Theorems.hex_39.hex_7e.Thm_P2M_GlobalTheory_InvAlg_eval__cmap_324157783e00
-- name    : P2M_GlobalTheory_InvAlg_eval__cmap_324157783e00
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:47:41.557028+00:00
-- url     : https://prove2.me/theorems/397e2ea8-578a-5405-bf87-bac75f6f9972
-- title:
--   P2 M Global Theory Inv Alg eval  cmap 324157783e00: P2 M Global Theory Inv Alg eval  cmap 324157783e00
-- statement:
--   The P2 M Global Theory Inv Alg eval  cmap 324157783e00 construction uses the P2 M Global Theory Inv Alg eval  cmap 324157783e00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPowCompAdicCompletionMapToQuotientPow.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPowCompAdicCompletionMapToQuotientPow.lean#L43-L47

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvAlg

theorem P2M_GlobalTheory_InvAlg_eval__cmap_324157783e00 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) (J : Ideal B)
    (h : I.map f ≤ J) (n : ℕ) (x : AdicCompletion I A) :
    AdicCompletion.evalₐ J n (cmap f I J h x) =
      Ideal.quotientMap (J ^ n) f (pow_le_comap f h n) (AdicCompletion.evalₐ I n x) := by sorry

alias «GlobalTheory».«InvAlg».«evalₐ_cmap» := P2M_GlobalTheory_InvAlg_eval__cmap_324157783e00
