-- Prove2me | Theorems.hex_36.hex_df.Thm_Formalism_MainNotions_BridgeLemma_geo_R
-- name    : Formalism.MainNotions.BridgeLemma.geo_R
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:04:40.402129+00:00
-- url     : https://prove2.me/theorems/36df70f3-914c-42d5-9c53-fe92f2dae254
-- title:
--   Bridge Lemma: geo R
-- statement:
--   The Bridge Lemma construction uses the geo R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L58-L68

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.MainNotions.BridgeLemma.geo_R (v : ι → S.V) (h : IsUnit (geoGram v).det) (z : S.V)
    (hz : z ∈ Submodule.span E (Set.range v)) (y : S.V) :
    S.hT z y = ∑ k, S.hT z (v k) * geoC v k y := by sorry
