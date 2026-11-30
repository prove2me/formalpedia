-- Prove2me | Theorems.hex_24.hex_6b.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_val_comp
-- name    : Formalism.MainNotions.G.symbolGeneratorData.md_val_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:18.277757+00:00
-- url     : https://prove2.me/theorems/246ba99b-f123-5b52-8fe0-c6cce078ea9c
-- title:
--   symbol Generator Data: md val comp
-- statement:
--   The symbol Generator Data construction uses the md val comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L75-L76

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R : Type} [CommRing R] {ι ι' : Type} {n : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.md_val_comp [Fintype ι] [NeZero n] (LL : Letters ι) (S : Set ι) (G : MvPolynomial (ι × Fin n) R) (d : ι → ℕ) :
    valS LL S G ≤ valS LL S (multidegreeComponent d G) := by sorry
