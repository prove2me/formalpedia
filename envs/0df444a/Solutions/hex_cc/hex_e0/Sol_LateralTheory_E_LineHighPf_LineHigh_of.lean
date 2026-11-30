-- Prove2me | solution 1 for LateralTheory.E.LineHighPf.LineHigh_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:57.794257+00:00
-- url     : https://prove2.me/submissions/a6d7a6d0-3344-4edb-a7e5-4576e6b297cc

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Theorems.hex_10.hex_e5.Thm_LateralTheory_E_LineHighPf_acyc_of_QAIC
import Theorems.hex_3d.hex_73.Thm_LateralTheory_E_LineHighPf_high_of_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LineHighPf
open LateralTheory.E.t_E2Cut
namespace LateralTheory.E.LineHighPf
theorem _root_.solution (hQ : QuotAcyc) (hM : MV) (hC : Cover2) : LineHigh := by
  intro H q i A _ _ hq Z p hp hZ n hn
  obtain ⟨U, V, f, g, hf, hg, hc, hU, hV, hW⟩ := hC q A hq p hp hZ
  exact high_of_cover H hM f g hc (acyc_of_QAIC H hQ hU) (acyc_of_QAIC H hQ hV) (acyc_of_QAIC H hQ hW) i n hn
end LateralTheory.E.LineHighPf
