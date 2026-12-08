-- Prove2me | Theorems.hex_00.hex_ad.Thm_Formalism_L2_Col_sl_insEquiv_of_val
-- name    : Formalism.L2.Col.sl_insEquiv_of_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:16:49.817644+00:00
-- url     : https://prove2.me/theorems/00ad023c-0db4-5548-ade8-7dce3649bcf2
-- title:
--   Col: sl ins Equiv of val
-- statement:
--   The Col construction uses the sl ins Equiv of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L451-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L451-L454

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
variable {κ : Type} [CommRing κ] {N c k N' : ℕ} (hk : k ≤ N) (hN' : N' = N + c)

theorem Formalism.L2.Col.sl_insEquiv_of_val (p : Fin N) (a : Fin N') (h : a.val = if p.val < k then p.val else p.val + c) :
    insEquiv N c k N' hk hN' a = Sum.inl p := by sorry
