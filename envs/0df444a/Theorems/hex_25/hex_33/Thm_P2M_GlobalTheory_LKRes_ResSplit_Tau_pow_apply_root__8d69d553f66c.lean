-- Prove2me | Theorems.hex_25.hex_33.Thm_P2M_GlobalTheory_LKRes_ResSplit_Tau_pow_apply_root__8d69d553f66c
-- name    : P2M_GlobalTheory_LKRes_ResSplit_Tau_pow_apply_root__8d69d553f66c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:50:22.363853+00:00
-- url     : https://prove2.me/theorems/2533fd31-0341-5992-b6e6-e2238af43104
-- title:
--   P2 M Global Theory LKRes Res Split Tau pow apply root  8d69d553f66c: P2 M Global Theory LKRes Res Split Tau pow apply root  8d69d553f66c
-- statement:
--   The P2 M Global Theory LKRes Res Split Tau pow apply root  8d69d553f66c construction uses the P2 M Global Theory LKRes Res Split Tau pow apply root  8d69d553f66c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusAutomorphismGcd.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusAutomorphismGcd.lean#L30-L37

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_c8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusAutomorphismGcd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit GlobalTheory.LKRes.ResSplit.Tau
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem P2M_GlobalTheory_LKRes_ResSplit_Tau_pow_apply_root__8d69d553f66c {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p} {q N : ℕ}
    (h : ∀ ζ : PadicAlgCl p, ζ ^ N = 1 → σ ζ = ζ ^ q) {ζ : PadicAlgCl p} (hζ : ζ ^ N = 1) (k : ℕ) :
    (σ ^ k) ζ = ζ ^ q ^ k := by sorry

alias «GlobalTheory».«LKRes».«ResSplit».«Tau».«pow_apply_root'» := P2M_GlobalTheory_LKRes_ResSplit_Tau_pow_apply_root__8d69d553f66c
