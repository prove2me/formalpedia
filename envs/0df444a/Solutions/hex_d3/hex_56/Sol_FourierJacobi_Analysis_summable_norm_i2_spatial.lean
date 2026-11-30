-- Prove2me | solution 1 for FourierJacobi.Analysis.summable_norm_i2_spatial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:36:58.409226+00:00
-- url     : https://prove2.me/submissions/868f65a3-f8e1-499f-bf5f-fb8373a8f6e6

import Definitions.hex_f8.hex_01.Def_FourierJacobi_Analysis_I2Complete
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_bf.hex_4d.Def_FourierJacobi_Analysis_I2Assembly
import Theorems.hex_53.hex_da.Thm_FourierJacobi_Analysis_summable_norm_i2_case10
import Theorems.hex_26.hex_a2.Thm_FourierJacobi_Analysis_summable_norm_i2_case1a
import Theorems.hex_04.hex_3a.Thm_FourierJacobi_Analysis_summable_norm_i2_case1b
import Theorems.hex_f5.hex_98.Thm_FourierJacobi_Analysis_summable_norm_i2_case2
import Theorems.hex_6a.hex_c2.Thm_FourierJacobi_Analysis_summable_norm_i2_case3a
import Theorems.hex_43.hex_26.Thm_FourierJacobi_Analysis_summable_norm_i2_case3b
import Theorems.hex_71.hex_95.Thm_FourierJacobi_Analysis_summable_norm_i2_case3c
import Theorems.hex_cd.hex_d1.Thm_FourierJacobi_Analysis_summable_norm_i2_case3d
import Theorems.hex_1b.hex_0b.Thm_FourierJacobi_Analysis_summable_norm_i2_case4
import Theorems.hex_fc.hex_80.Thm_FourierJacobi_Analysis_summable_norm_i2_case5
import Theorems.hex_e6.hex_46.Thm_FourierJacobi_Analysis_summable_norm_i2_case6a
import Theorems.hex_2e.hex_ac.Thm_FourierJacobi_Analysis_summable_norm_i2_case6aa
import Theorems.hex_86.hex_c6.Thm_FourierJacobi_Analysis_summable_norm_i2_case6aaa
import Theorems.hex_d0.hex_e8.Thm_FourierJacobi_Analysis_summable_norm_i2_case6b
import Theorems.hex_72.hex_ff.Thm_FourierJacobi_Analysis_summable_norm_i2_case6bb
import Theorems.hex_ec.hex_91.Thm_FourierJacobi_Analysis_summable_norm_i2_case6bbb
import Theorems.hex_12.hex_43.Thm_FourierJacobi_Analysis_summable_norm_i2_case6c
import Theorems.hex_6d.hex_d3.Thm_FourierJacobi_Analysis_summable_norm_i2_case6cc
import Theorems.hex_63.hex_9f.Thm_FourierJacobi_Analysis_summable_norm_i2_case6ccc
import Theorems.hex_58.hex_bc.Thm_FourierJacobi_Analysis_summable_norm_i2_case7
import Theorems.hex_c0.hex_7d.Thm_FourierJacobi_Analysis_summable_norm_i2_case8a
import Theorems.hex_0a.hex_b1.Thm_FourierJacobi_Analysis_summable_norm_i2_case8b
import Theorems.hex_85.hex_19.Thm_FourierJacobi_Analysis_summable_norm_i2_case8c
import Theorems.hex_c9.hex_07.Thm_FourierJacobi_Analysis_summable_norm_i2_case8d
import Theorems.hex_90.hex_b2.Thm_FourierJacobi_Analysis_summable_norm_i2_case9


set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace FourierJacobi.Analysis
theorem _root_.solution (q t d U V T : ℂ) (ν : Fin 25)
    (h : GeometricRange t d U V T) :
    Summable (fun p : I2SpatialRow ν => ‖i2SpatialTerm q t d U V T ν p.val‖) := by
  fin_cases ν
  · exact summable_norm_i2_case1a q t d U V T h.t2 h.p
  · exact summable_norm_i2_case1b q t d U V T h.t2
  · exact summable_norm_i2_case2 q t d U V T h.t2 h.p h.g
  · exact summable_norm_i2_case3a q t d U V T h.t2 h.p h.e
  · exact summable_norm_i2_case3b q t d U V T h.p h.e
  · exact summable_norm_i2_case3c q t d U V T h.p h.e
  · exact summable_norm_i2_case3d q t d U V T h.p h.e
  · exact summable_norm_i2_case4 q t d U V T h.p h.e h.f
  · exact summable_norm_i2_case5 q t d U V T h.p h.f h.g
  · exact summable_norm_i2_case6a q t d U V T h.t2
  · exact summable_norm_i2_case6aa q t d U V T h.t2
  · exact summable_norm_i2_case6aaa q t d U V T h.t2 h.g
  · exact summable_norm_i2_case6b q t d U V T h.t2
  · exact summable_norm_i2_case6bb q t d U V T h.t2
  · exact summable_norm_i2_case6bbb q t d U V T h.g
  · exact summable_norm_i2_case6c q t d U V T h.t2 h.n
  · exact summable_norm_i2_case6cc q t d U V T h.t2 h.n
  · exact summable_norm_i2_case6ccc q t d U V T h.n h.g
  · exact summable_norm_i2_case7 q t d U V T h.t2 h.n h.g
  · exact summable_norm_i2_case8a q t d U V T h.t2 h.n h.e
  · exact summable_norm_i2_case8b q t d U V T h.n h.e
  · exact summable_norm_i2_case8c q t d U V T h.n h.e
  · exact summable_norm_i2_case8d q t d U V T h.n h.e
  · exact summable_norm_i2_case9 q t d U V T h.n h.e h.f
  · exact summable_norm_i2_case10 q t d U V T h.n h.f h.g
end FourierJacobi.Analysis
