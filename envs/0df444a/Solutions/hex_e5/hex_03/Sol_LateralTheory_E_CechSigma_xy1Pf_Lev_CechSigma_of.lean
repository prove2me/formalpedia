-- Prove2me | solution 1 for LateralTheory.E.CechSigma_xy1Pf_Lev.CechSigma_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:03:11.649151+00:00
-- url     : https://prove2.me/submissions/6d5efe90-7b89-471d-ae5d-265e487bf330

import Definitions.hex_7a.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_EqvOfCompRight
import Definitions.hex_5a.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_CechSigmaOf
import Theorems.hex_39.hex_80.Thm_LateralTheory_E_CechSigma_xy1Pf_Lev_LevelIso_of
import Theorems.hex_01.hex_0d.Thm_LateralTheory_E_CechSigmaProof_CechSigma_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CechSigma_xy1Pf_Lev
open LateralTheory.E.CechSigmaProof
namespace LateralTheory.E.CechSigma_xy1Pf_Lev
theorem _root_.solution (hY : CechYoneda) (hS : SchemeLevel) : ZariskiLocalCech.CechSigma :=
  LateralTheory.E.CechSigmaProof.CechSigma_of (LevelIso_of hY hS)
end LateralTheory.E.CechSigma_xy1Pf_Lev
