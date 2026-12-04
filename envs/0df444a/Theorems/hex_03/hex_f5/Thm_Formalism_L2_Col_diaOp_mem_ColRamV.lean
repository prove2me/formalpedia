-- Prove2me | Theorems.hex_03.hex_f5.Thm_Formalism_L2_Col_diaOp_mem_ColRamV
-- name    : Formalism.L2.Col.diaOp_mem_ColRamV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:26:18.91365+00:00
-- url     : https://prove2.me/theorems/03f57eaf-ec7c-5cc2-bb45-a53871ddb8fc
-- title:
--   Col: dia Op mem Col Ram V
-- statement:
--   The Col construction uses the dia Op mem Col Ram V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L304-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L304-L306

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.diaOp_mem_ColRamV (u : Pr.Word) (j : ℕ) (P : {P // P ∈ Pr.vT u}) (c : (𝓞 X.E ⧸ P.1.asIdeal)ˣ)
    {φ : ColV W Ch u j} (hφ : φ ∈ ColRamV W Ch u j) : diaOp W Ch u j P c φ ∈ ColRamV W Ch u j := by sorry
