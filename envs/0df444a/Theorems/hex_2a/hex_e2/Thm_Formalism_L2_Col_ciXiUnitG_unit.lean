-- Prove2me | Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
-- name    : Formalism.L2.Col.ciXiUnitG.unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:35:55.149549+00:00
-- url     : https://prove2.me/theorems/2ae2aea0-bfbb-53de-971f-a46fdc8c3af2
-- title:
--   ci Xi Unit G: unit
-- statement:
--   The ci Xi Unit G construction uses the unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1607-L1617
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1607-L1617

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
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
variable {X : Fields} {Pr : Primes X}
variable {R : Ranks} (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.ciXiUnitG.unit (hPr : Pr.Ok) {xi0 : X.E} (h : ciXiUnitG Pr xi0) (w : HeightOneSpectrum (𝓞 X.E)) (hw : w ∈ Pr.vGs) :
    IntAt w xi0 ∧ redP w xi0 ≠ 0 := by sorry
