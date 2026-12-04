-- Prove2me | Theorems.hex_2a.hex_6f.Thm_P2M_GlobalTheory_HeckeLieBC_epsMul_one__7be7eecc6da0
-- name    : P2M_GlobalTheory_HeckeLieBC_epsMul_one__7be7eecc6da0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:55.184589+00:00
-- url     : https://prove2.me/theorems/2a6fe93f-ea54-4a8c-9b6c-b85cc1b452a9
-- title:
--   P2 M Global Theory Hecke Lie BC eps Mul one  7be7eecc6da0: P2 M Global Theory Hecke Lie BC eps Mul one  7be7eecc6da0
-- statement:
--   The P2 M Global Theory Hecke Lie BC eps Mul one  7be7eecc6da0 construction uses the P2 M Global Theory Hecke Lie BC eps Mul one  7be7eecc6da0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LieDividedHomTangentImageBaseChange.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LieDividedHomTangentImageBaseChange.lean#L22-L24

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
import Definitions.hex_07.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieDividedHomTangentImageBaseChange
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLieImg IsLinHom IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeckeLieBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}

theorem P2M_GlobalTheory_HeckeLieBC_epsMul_one__7be7eecc6da0 {R : Type} [CommRing R] : epsMul (1 : R) = RingHom.id _ := by sorry

alias «GlobalTheory».«HeckeLieBC».«epsMul_one'» := P2M_GlobalTheory_HeckeLieBC_epsMul_one__7be7eecc6da0
