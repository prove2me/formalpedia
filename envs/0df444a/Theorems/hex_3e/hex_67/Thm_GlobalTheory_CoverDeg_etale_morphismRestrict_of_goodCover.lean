-- Prove2me | Theorems.hex_3e.hex_67.Thm_GlobalTheory_CoverDeg_etale_morphismRestrict_of_goodCover
-- name    : GlobalTheory.CoverDeg.etale_morphismRestrict_of_goodCover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:32:15.625493+00:00
-- url     : https://prove2.me/theorems/3e67f056-f1fa-5784-bb72-61f2e9c56648
-- title:
--   Cover Deg: etale morphism Restrict of good Cover
-- statement:
--   The Cover Deg construction uses the etale morphism Restrict of good Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineEtalePullbackCoordinatesGoodCover.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineEtalePullbackCoordinatesGoodCover.lean#L12-L23

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCover
import Definitions.hex_1b.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtalePullbackCoordinatesGoodCover
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Points
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDeg

theorem GlobalTheory.CoverDeg.etale_morphismRestrict_of_goodCover {k : Type} [CommRing k] {X Y : Scheme.{0}}
    (p : X ⟶ Sp k) (π : Y ⟶ X) (D δ : ℕ) (U : X.Opens) (hG : GoodCover p π D δ U) :
    Etale (π ∣_ U) := by sorry
