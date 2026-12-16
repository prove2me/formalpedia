-- Prove2me | Theorems.hex_42.hex_0a.Thm_GlobalTheory_FieldPts_val_spMap
-- name    : GlobalTheory.FieldPts.val_spMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:23:27.259147+00:00
-- url     : https://prove2.me/theorems/420acf2c-12cf-5c9a-b5b9-bff04a129082
-- title:
--   Field Pts: val sp Map
-- statement:
--   The Field Pts construction uses the val sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagSpaceUniqueLiftAnyField.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagSpaceUniqueLiftAnyField.lean#L59-L66

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenFrameBasePointLiftsUniqueFlagSpace
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriesFlagsIffAdaptedFrameAtImageStatement
import Definitions.hex_e8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecMapFieldCancel
import Definitions.hex_2b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceUniqueLiftAnyField
import Theorems.hex_ba.hex_2f.Thm_GlobalTheory_PeriodCompare_val_spMap
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.FlagBundle GlobalTheory.ZH
open GlobalTheory GlobalTheory.FieldPts

theorem GlobalTheory.FieldPts.val_spMap {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) {K L : Type} [Field K]
    [Field L] (ι : K →+* L) (p : Sp K ⟶ M.Z) (x : Ω) : M.val (spMap ι ≫ p) x = ι (M.val p x) := by sorry
