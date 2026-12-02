-- Prove2me | solution 1 for LateralTheory.E.CechSigma_xy1Pf_Yo.CechSigma_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:09:11.381261+00:00
-- url     : https://prove2.me/submissions/3029c4d3-f103-4f94-bd5f-b66ea6b68dbf

import Definitions.hex_5a.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_CechSigmaOf
import Definitions.hex_bd.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_CechYoneda
import Theorems.hex_21.hex_79.Thm_LateralTheory_E_CechSigma_xy1Pf_Yo_cechYoneda
import Theorems.hex_01.hex_0d.Thm_LateralTheory_E_CechSigmaProof_CechSigma_of
import Theorems.hex_e5.hex_03.Thm_LateralTheory_E_CechSigma_xy1Pf_Lev_CechSigma_of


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
open LateralTheory LateralTheory.E LateralTheory.E.CechSigma_xy1Pf_Yo
open LateralTheory.E.CechSigmaProof LateralTheory.E.CechSigma_xy1Pf_Lev
namespace LateralTheory.E.CechSigma_xy1Pf_Yo
theorem _root_.solution (hS : SchemeLevel) : ZariskiLocalCech.CechSigma :=
  LateralTheory.E.CechSigma_xy1Pf_Lev.CechSigma_of cechYoneda hS
end LateralTheory.E.CechSigma_xy1Pf_Yo
