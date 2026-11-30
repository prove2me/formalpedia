-- Prove2me | Theorems.hex_25.hex_14.Thm_P2M_LateralTheory_EtaleFoundations_TwSide_map_comp__01dbda091f53
-- name    : P2M_LateralTheory_EtaleFoundations_TwSide_map_comp__01dbda091f53
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:21.116133+00:00
-- url     : https://prove2.me/theorems/2514b0eb-ce48-5186-9359-01aeebd99f44
-- title:
--   P2 M Lateral Theory Etale Foundations Tw Side map comp  01dbda091f53: P2 M Lateral Theory Etale Foundations Tw Side map comp  01dbda091f53
-- statement:
--   The P2 M Lateral Theory Etale Foundations Tw Side map comp  01dbda091f53 construction uses the P2 M Lateral Theory Etale Foundations Tw Side map comp  01dbda091f53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTwistSidePf.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTwistSidePf.lean#L48-L49

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_aa.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTwistedResolutionOfExistenceBoundAndS
import Definitions.hex_ba.hex_13.Def_Development_EtaleCohomology_TateTwists_EtaleTensorHomDescendsAlongTensorPairing
import Definitions.hex_2f.hex_69.Def_Development_EtaleCohomology_TateTwists_TtTwistSidePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwSide
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_TwSide_map_comp__01dbda091f53 {F G H : Shv R} (f : F ⟶ G) (g : G ⟶ H) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (f ≫ g) x = Sec.map g (Sec.map f x) := by sorry

alias «LateralTheory».«EtaleFoundations».«TwSide».«map_comp'» := P2M_LateralTheory_EtaleFoundations_TwSide_map_comp__01dbda091f53
