-- Prove2me | Theorems.hex_18.hex_24.Thm_Formalism_L2_Col_sl_ocbH
-- name    : Formalism.L2.Col.sl_ocbH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:16:15.852392+00:00
-- url     : https://prove2.me/theorems/1824ee0c-f54c-5457-aa3e-dce12b5eca7d
-- title:
--   Col: sl ocb H
-- statement:
--   The Col construction uses the sl ocb H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L302-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L302-L320

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem Formalism.L2.Col.sl_ocbH {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (m2 : ℕ) (hm : R.m = m2 + 2) :
    ∀ j, j ≤ m2 + 1 → ∀ (w : {w // w ∈ Pr.vGs}) (hbar : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)),
      hbar ∈ (colLevSym Ch j w).H ↔ ocbXPat R.k R.rS j R.t hbar := by sorry
