-- Prove2me | Theorems.hex_2b.hex_91.Thm_Formalism_L2_Col_hiConj_of_conjP
-- name    : Formalism.L2.Col.hiConj_of_conjP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:05:57.50227+00:00
-- url     : https://prove2.me/theorems/2b919c31-05f0-5468-8c73-f85d63661521
-- title:
--   Col: hi Conj of conj P
-- statement:
--   The Col construction uses the hi Conj of conj P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L65-L68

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

theorem Formalism.L2.Col.hiConj_of_conjP {P : HeightOneSpectrum (𝓞 E)} (hP : conjPrime₂ P = P) : HiConj P.asIdeal := by sorry
