-- Prove2me | Theorems.hex_45.hex_a0.Thm_Formalism_L2_Col_hiw_closure
-- name    : Formalism.L2.Col.hiw_closure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:00:24.39881+00:00
-- url     : https://prove2.me/theorems/45a017b4-7fb5-5cdb-bc94-f0e8114804be
-- title:
--   Col: hiw closure
-- statement:
--   The Col construction uses the hiw closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHIw.lean#L72-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHIw.lean#L72-L88

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
import Definitions.hex_b1.hex_15.Def_Formalism_LocalToGlobal_Columns_TiedHIw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
open Formalism.L2.Forms (kv redM InJ aOf fcOf)
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Col.hiw_closure {κ κ' : Type} [Field κ] [Field κ'] (e : κ ≃+* κ') {n : ℕ} (H : Subgroup (GL (Fin n) κ))
    (hH : ∀ M : GL (Fin n) κ, M ∈ H ↔ ∀ p q : Fin n, (q < p → (M : Matrix (Fin n) (Fin n) κ).map e p q = 0) ∧
      (M : Matrix (Fin n) (Fin n) κ).map e p p = 1)
    (y : GL (Fin n) κ') (hy : y ∈ Subgroup.closure (upperUni n κ')) :
    ∃ M ∈ H, (M : Matrix (Fin n) (Fin n) κ).map e = (y : Matrix (Fin n) (Fin n) κ') := by sorry
