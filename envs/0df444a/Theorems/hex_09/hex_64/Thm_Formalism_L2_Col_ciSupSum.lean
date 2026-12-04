-- Prove2me | Theorems.hex_09.hex_64.Thm_Formalism_L2_Col_ciSupSum
-- name    : Formalism.L2.Col.ciSupSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:24:58.615687+00:00
-- url     : https://prove2.me/theorems/0964d2bf-8362-5d9f-b5c8-9be50a2a4a0c
-- title:
--   Col: ci Sup Sum
-- statement:
--   The Col construction uses the ci Sup Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L999-L1018
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L999-L1018

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem Formalism.L2.Col.ciSupSum {κ : Type} [CommRing κ] {n a : ℕ} {S : Finset ℕ} (M : Matrix (Fin n) (Fin n) κ) :
    supSum a S M = ∑ i ∈ Finset.range n,
      if h : i + 1 < n ∧ i + 1 < a ∧ i ∈ S then M ⟨i, by omega⟩ ⟨i + 1, h.1⟩ else 0 := by sorry
