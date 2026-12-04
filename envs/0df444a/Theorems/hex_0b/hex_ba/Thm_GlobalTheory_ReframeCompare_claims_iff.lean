-- Prove2me | Theorems.hex_0b.hex_ba.Thm_GlobalTheory_ReframeCompare_claims_iff
-- name    : GlobalTheory.ReframeCompare.claims_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:10:42.813121+00:00
-- url     : https://prove2.me/theorems/0bba3c7c-56f4-5205-8a17-1235c748541b
-- title:
--   Reframe Compare: claims iff
-- statement:
--   The Reframe Compare construction uses the claims iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/TanLinOfCombLinear.lean#L295-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/TanLinOfCombLinear.lean#L295-L306

import Mathlib
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointFieldFromTestRing
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_99.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TanLinOfCombLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)

theorem GlobalTheory.ReframeCompare.claims_iff : Claims Xo c ↔
    FrBaseChg Xo c ∧ ReFrame Xo c ∧ XoNumPt Xo c ∧ TanLin Xo ∧ IntDiagUnit Xo c ∧ CombLinear := by sorry
