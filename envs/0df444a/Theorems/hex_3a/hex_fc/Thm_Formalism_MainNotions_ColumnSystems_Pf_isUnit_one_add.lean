-- Prove2me | Theorems.hex_3a.hex_fc.Thm_Formalism_MainNotions_ColumnSystems_Pf_isUnit_one_add
-- name    : Formalism.MainNotions.ColumnSystems.Pf.isUnit_one_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:06:38.623375+00:00
-- url     : https://prove2.me/theorems/3afc8f92-bd9b-5684-bd01-dbf550913069
-- title:
--   Pf: is Unit one add
-- statement:
--   The Pf construction uses the is Unit one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FactorsOfPerturb.lean#L57-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FactorsOfPerturb.lean#L57-L70

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.ColumnSystems.Pf.isUnit_one_add {n : ℕ} {w : O} (hw : Irreducible w) (N : Matrix (Fin n) (Fin n) O) :
    IsUnit (1 + w • N : Matrix (Fin n) (Fin n) O) := by sorry
