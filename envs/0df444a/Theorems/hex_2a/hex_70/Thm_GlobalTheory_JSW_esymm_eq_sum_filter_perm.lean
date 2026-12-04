-- Prove2me | Theorems.hex_2a.hex_70.Thm_GlobalTheory_JSW_esymm_eq_sum_filter_perm
-- name    : GlobalTheory.JSW.esymm_eq_sum_filter_perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:38:33.392646+00:00
-- url     : https://prove2.me/theorems/2a70e14d-b4a7-50cd-a4eb-7c12fdae4471
-- title:
--   JSW: esymm eq sum filter perm
-- statement:
--   The JSW construction uses the esymm eq sum filter perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EsymmEqSumFilterPerm.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EsymmEqSumFilterPerm.lean#L7-L13

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_6f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmEqSumFilterPerm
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
open scoped Classical
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.esymm_eq_sum_filter_perm (n j : ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.esymm (Fin n) ℤ j =
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J => J.card = j),
        ∏ k ∈ J, (MvPolynomial.X (σ k) : MvPolynomial (Fin n) ℤ) := by sorry
