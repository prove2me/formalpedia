-- Prove2me | solution 1 for LateralTheory.E.TruncationPieces.Filt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:54:41.332091+00:00
-- url     : https://prove2.me/submissions/0f2eb692-7bb7-46ae-8e15-0798f016ff72

import Definitions.hex_7f.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_TruncationPieces
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Theorems.hex_e2.hex_1d.Thm_LateralTheory_E_FiltPf_tower_of
import Theorems.hex_70.hex_5e.Thm_LateralTheory_E_TruncationPieces_Filt_of_tower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces
open LateralTheory.E.FiltPf
namespace LateralTheory.E.TruncationPieces
theorem _root_.solution (hB : TowerFin) (hT : Trunc) : LateralTheory.E.TruncationPieces.Filt :=
  LateralTheory.E.TruncationPieces.Filt_of_tower (tower_of hB hT)
end LateralTheory.E.TruncationPieces
