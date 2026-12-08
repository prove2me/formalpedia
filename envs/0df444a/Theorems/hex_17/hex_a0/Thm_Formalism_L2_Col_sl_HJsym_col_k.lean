-- Prove2me | Theorems.hex_17.hex_a0.Thm_Formalism_L2_Col_sl_HJsym_col_k
-- name    : Formalism.L2.Col.sl_HJsym_col_k
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:18:56.70899+00:00
-- url     : https://prove2.me/theorems/17a0f3ce-5b60-586d-9fcc-019e4eeda6aa
-- title:
--   Col: sl HJsym col k
-- statement:
--   The Col construction uses the sl HJsym col k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L17-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L17-L49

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
variable {κ : Type} [CommRing κ]

theorem Formalism.L2.Col.sl_HJsym_col_k {n r k t j rS : ℕ} (h : r ≤ n) (hr : r = k + 2 * rS + 1) {M : GL (Fin n) κ}
    (hM : M ∈ HJsym κ n k r t j rS h) (i : Fin n) (hk : k < n) :
    (M : Matrix (Fin n) (Fin n) κ) i ⟨k, hk⟩ = if i.val = k then 1 else 0 := by sorry
