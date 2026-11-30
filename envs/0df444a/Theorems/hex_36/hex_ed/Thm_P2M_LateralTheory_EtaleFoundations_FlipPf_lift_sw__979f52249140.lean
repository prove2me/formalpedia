-- Prove2me | Theorems.hex_36.hex_ed.Thm_P2M_LateralTheory_EtaleFoundations_FlipPf_lift_sw__979f52249140
-- name    : P2M_LateralTheory_EtaleFoundations_FlipPf_lift_sw__979f52249140
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:06.583203+00:00
-- url     : https://prove2.me/theorems/36ed231f-039b-5e92-9e5f-1b2baf4758a2
-- title:
--   P2 M Lateral Theory Etale Foundations Flip Pf lift sw  979f52249140: P2 M Lateral Theory Etale Foundations Flip Pf lift sw  979f52249140
-- statement:
--   The P2 M Lateral Theory Etale Foundations Flip Pf lift sw  979f52249140 construction uses the P2 M Lateral Theory Etale Foundations Flip Pf lift sw  979f52249140 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/IsTensorFlip.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/IsTensorFlip.lean#L100-L103

import Definitions.hex_db.hex_67.Def_Development_EtaleCohomology_TateTwists_EtaleComplexPairingFlipExists
import Definitions.hex_4e.hex_33.Def_Development_EtaleCohomology_TateTwists_IsTensorFlip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FlipPf
open GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_FlipPf_lift_sw__979f52249140 {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0}) (w : ℤ) (x : Tens J I U w) :
    μ.lift U w (sw J I U w x) = (flipPair μ).lift U w x := by sorry

alias «LateralTheory».«EtaleFoundations».«FlipPf».«lift_sw'» := P2M_LateralTheory_EtaleFoundations_FlipPf_lift_sw__979f52249140
