-- Prove2me | Theorems.hex_0a.hex_73.Thm_Formalism_MainNotions_BridgeLemma_geo_hsk
-- name    : Formalism.MainNotions.BridgeLemma.geo_hsk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:07:51.229339+00:00
-- url     : https://prove2.me/theorems/0a73e455-7afc-555e-a1da-a2fdc09bb9be
-- title:
--   Bridge Lemma: geo hsk
-- statement:
--   The Bridge Lemma construction uses the geo hsk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L414-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L414-L432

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}

theorem Formalism.MainNotions.BridgeLemma.geo_hsk (F : FlagG S r T) (F' : FlagG S r T') (hj : j ≤ r + 1) (A A' : Matrix (Fin j) (Fin j) E)
    (hA : StrictUp A) (hA' : StrictUp A')
    (hR : Aᴴ * (Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj) +
      (Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj) * A' = 0) (i k : Fin j ⊕ Fin j) :
    S.hT (geoW F F' hj A A' i) (geoV F F' hj k) + S.hT (geoV F F' hj i) (geoW F F' hj A A' k) = 0 := by sorry
