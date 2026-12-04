-- Prove2me | Theorems.hex_06.hex_74.Thm_Formalism_L2_Col_hiConj_split
-- name    : Formalism.L2.Col.hiConj_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:00:02.653348+00:00
-- url     : https://prove2.me/theorems/0674fd05-cdf8-5c52-8a9e-45df42ba160b
-- title:
--   Col: hi Conj split
-- statement:
--   The Col construction uses the hi Conj split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L70-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L70-L82

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.hiConj_split (P : HeightOneSpectrum (𝓞 E)) : HiConj (P.asIdeal * (conjPrime₂ P).asIdeal) := by sorry
