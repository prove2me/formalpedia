-- Prove2me | Theorems.hex_23.hex_d9.Thm_Formalism_L2_Col_sl_lamJsym_ent
-- name    : Formalism.L2.Col.sl_lamJsym_ent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:17:07.836836+00:00
-- url     : https://prove2.me/theorems/23d9c250-c230-50fc-bf09-1eaaa526138b
-- title:
--   Col: sl lam Jsym ent
-- statement:
--   The Col construction uses the sl lam Jsym ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L516-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L516-L546

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ K : Type} [CommRing κ] [Field K]

theorem Formalism.L2.Col.sl_lamJsym_ent (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {n k r t j rS c N : ℕ} (h : r ≤ n) (hr0 : r = k + 2 * rS + 1)
    (hr : r = k + j + c) (hn : n = r + j * t) (ht : 0 < t) (M : ↥(HJsym κ n k r t j rS h)) (Mx : GL (Fin N) κ)
    (hY1 : ∀ i, i + 1 < k → ocbM M.1 i (i + 1) = ocbM Mx i (i + 1))
    (hY2 : ∀ i, k ≤ i → i < k + c → ocbM M.1 i (i + 1) = 0)
    (hY3 : ∀ i, k + c ≤ i → ocbM M.1 i (i + 1) = ocbM Mx (i - c) (i - c + 1))
    (hB : ∀ s, s < j → ∀ a b : ℕ, ocbM M.1 (r + s * t + a) (r + s * t + b) = ocbM Mx (k + j + s * t + a) (k + j + s * t + b)) :
    ((lamJsym ψ χ n k r t j rS h M : Kˣ) : K) = ocbXLam ψ χ k j t Mx := by sorry
