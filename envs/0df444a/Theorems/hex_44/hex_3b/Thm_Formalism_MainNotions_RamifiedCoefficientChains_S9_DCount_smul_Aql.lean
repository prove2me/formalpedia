-- Prove2me | Theorems.hex_44.hex_3b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_smul_Aql
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.smul_Aql
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:57:16.377644+00:00
-- url     : https://prove2.me/theorems/443b1cc9-fb7c-582b-a0a8-2b8948f603d5
-- title:
--   DCount: smul Aql
-- statement:
--   The DCount construction uses the smul Aql property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean#L104-L106

import Mathlib
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
open Module PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {R : Type} [AddCommGroup R] [Module O R]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.smul_Aql (k c : ℕ) (l a : O) (y : Aql O k c l) :
    a • y = Ideal.Quotient.mk _ (C a) * y := by sorry
