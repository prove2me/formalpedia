-- Prove2me | Theorems.hex_25.hex_33.Thm_UpperTheory_Gal_Seam_pieceInS
-- name    : UpperTheory.Gal.Seam.pieceInS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:46:50.956465+00:00
-- url     : https://prove2.me/theorems/25334acf-ad59-5c5f-9080-bc9cf3cb92b0
-- title:
--   Seam: piece In S
-- statement:
--   The Seam construction uses the piece In S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/PieceInS.lean#L126-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/PieceInS.lean#L126-L170

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_eb.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PBcGal
import Definitions.hex_29.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PBcSplits
import Definitions.hex_7f.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsBasic
import Definitions.hex_65.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsPts
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PIsoPts
import Definitions.hex_d0.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PPtsOfSplits
import Definitions.hex_7b.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_PieceInS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV TensorProduct
open UpperTheory.Gal.Seam

theorem UpperTheory.Gal.Seam.pieceInS :
    GlobalTheory.GalV.VInv → HopEx → PieceIn := by sorry
