-- Prove2me | solution 1 for Formalism.HN.PolygonExample.rk_Lx
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T03:00:45.013494+00:00
-- url     : https://prove2.me/submissions/63528e43-c557-4da3-9bc1-082d49dcae86

import Definitions.hex_a7.hex_4b.Def_Formalism_HarderNarasimhan_DegSupermodZ
import Definitions.hex_27.hex_7c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SatBasic
import Definitions.hex_4e.hex_6b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNSlopes
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_54.hex_10.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Example
import Theorems.hex_24.hex_95.Thm_Formalism_HN_PolygonExample_vx_li
import Theorems.hex_1a.hex_3f.Thm_Formalism_HN_PolygonExample_Lx_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
noncomputable section
open Formalism Formalism.HN
open Formalism.HN.PolygonExample
namespace Formalism.HN.PolygonExample
theorem _root_.solution : Formalism.F.rk Lx = 2 := by
  rw [Formalism.F.rk, Lx_eq, finrank_span_eq_card vx_li]
  simp
end Formalism.HN.PolygonExample
