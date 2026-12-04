-- Prove2me | Theorems.hex_31.hex_4d.Thm_P2M_GlobalTheory_JSW_eval__hsymm_fin_82a0631be9b4
-- name    : P2M_GlobalTheory_JSW_eval__hsymm_fin_82a0631be9b4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:04.132055+00:00
-- url     : https://prove2.me/theorems/314d1ea1-f4e6-5be3-acb7-0d7512ae262f
-- title:
--   P2 M Global Theory JSW eval  hsymm fin 82a0631be9b4: P2 M Global Theory JSW eval  hsymm fin 82a0631be9b4
-- statement:
--   The P2 M Global Theory JSW eval  hsymm fin 82a0631be9b4 construction uses the P2 M Global Theory JSW eval  hsymm fin 82a0631be9b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MkSumProdHsymmMulProdOneSub.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MkSumProdHsymmMulProdOneSub.lean#L59-L65

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MkSumProdHsymmMulProdOneSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open GlobalTheory GlobalTheory.JSW

theorem P2M_GlobalTheory_JSW_eval__hsymm_fin_82a0631be9b4 {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) α (MvPolynomial.hsymm (Fin n) ℤ k) =
      ∑ l ∈ Finset.Nat.antidiagonalTuple n k, ∏ i, α i ^ l i := by sorry

alias «GlobalTheory».«JSW».«eval₂_hsymm_fin» := P2M_GlobalTheory_JSW_eval__hsymm_fin_82a0631be9b4
