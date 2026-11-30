-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_sum__bf2d66d86f34
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:50:33.958882+00:00
-- url     : https://prove2.me/submissions/be11a248-770e-402a-851c-82009b90c1f7

import Definitions.hex_2a.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XepolNatDegree
import Definitions.hex_67.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalNablaHolds
import Theorems.hex_02.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_fst_sum
import Theorems.hex_31.hex_fc.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_sum
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → Q.Pr V) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  first
  | exact Prod.fst_sum
  | exact map_sum (AddMonoidHom.fst (Module.End ℂ V) (Module.End ℂ V)ᵐᵒᵖ) f s
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
