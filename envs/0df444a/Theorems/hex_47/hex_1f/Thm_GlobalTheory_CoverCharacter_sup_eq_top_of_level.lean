-- Prove2me | Theorems.hex_47.hex_1f.Thm_GlobalTheory_CoverCharacter_sup_eq_top_of_level
-- name    : GlobalTheory.CoverCharacter.sup_eq_top_of_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:33:34.829303+00:00
-- url     : https://prove2.me/theorems/471fbfd5-1cad-57e5-8ecc-53f893341946
-- title:
--   Cover Character: sup eq top of level
-- statement:
--   The Cover Character construction uses the sup eq top of level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSimInducing.lean#L15-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSimInducing.lean#L15-L40

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSimInducing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
open GlobalTheory GlobalTheory.CoverCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.CoverCharacter.sup_eq_top_of_level (l l₂ : Level H) (p : ℕ) (I : Ideal (𝓞 E)) (hM : l₂.M = l.M * p)
    (hp : Nat.Coprime p l.M) (hI : l₂.Mb = l.Mb * I) : l.Mb ⊔ I = ⊤ := by sorry
