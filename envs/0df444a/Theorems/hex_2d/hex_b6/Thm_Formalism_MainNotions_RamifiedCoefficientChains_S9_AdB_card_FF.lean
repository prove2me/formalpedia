-- Prove2me | Theorems.hex_2d.hex_b6.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_card_FF
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB.card_FF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:44:13.516989+00:00
-- url     : https://prove2.me/theorems/2db66b28-640b-5382-a1aa-c0d7a7e741b2
-- title:
--   Ad B: card FF
-- statement:
--   The Ad B construction uses the card FF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingClausesAtUniformizer.lean#L189-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingClausesAtUniformizer.lean#L189-L219

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
variable {O LL : Type*} [CommRing O] [IsDomain O] [Field LL] [Algebra O LL] [IsFractionRing O LL]
variable {ι : Type*} [Fintype ι]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB.card_FF (G : Submodule LL (ι → LL)) (b' : Basis ι O (ι → O))
    (h : FF G = span O (b' '' {i | b' i ∈ FF G})) :
    finrank LL G = (Finset.univ.filter fun i => b' i ∈ FF (O := O) G).card := by sorry
