-- Prove2me | Theorems.hex_18.hex_3e.Thm_Formalism_MainNotions_ColumnSystems_Pf_vLEO_iff
-- name    : Formalism.MainNotions.ColumnSystems.Pf.vLEO_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:57:27.792215+00:00
-- url     : https://prove2.me/theorems/183e00c0-8da0-4815-a71c-0d272f91ba1a
-- title:
--   Pf: v LEO iff
-- statement:
--   The Pf construction uses the v LEO iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FactorsOfPerturb.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FactorsOfPerturb.lean#L24-L45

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

theorem Formalism.MainNotions.ColumnSystems.Pf.vLEO_iff {p : ℕ} {w : O} (hw : Irreducible w) (h2 : w ^ 2 = (p : O)) {x : O} (hx : x ≠ 0) (D : ℝ) :
    vLEO p x D ↔ (dvrOrderNat x : ℝ) / 2 ≤ D := by sorry
