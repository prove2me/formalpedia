-- Prove2me | Theorems.hex_17.hex_f8.Thm_GlobalTheory_CompRat_SplitSum_splitLat_sum
-- name    : GlobalTheory.CompRat.SplitSum.splitLat_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:54:05.055476+00:00
-- url     : https://prove2.me/theorems/17f883eb-c965-58bc-8cad-16f83280e188
-- title:
--   Split Sum: split Lat sum
-- statement:
--   The Split Sum construction uses the split Lat sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsSplitLatticeDatumEverySignature.lean#L39-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsSplitLatticeDatumEverySignature.lean#L39-L78

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_2d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumSumAndAllSignatures
import Definitions.hex_8c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjDatum
import Definitions.hex_be.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfDefiniteStatement
import Definitions.hex_74.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignature
import Theorems.hex_3e.hex_70.Thm_GlobalTheory_CompRatModel_splitLat_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.SplitSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompRat.SplitSum.splitLat_sum {D D' : Datum H} (h : SplitLat D) (h' : SplitLat D') : SplitLat (DatumSum.sumDatum D D') := by sorry
