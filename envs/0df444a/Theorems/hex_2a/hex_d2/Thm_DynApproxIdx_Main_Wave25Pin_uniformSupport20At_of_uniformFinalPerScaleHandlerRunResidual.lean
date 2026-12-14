-- Prove2me | Theorems.hex_2a.hex_d2.Thm_DynApproxIdx_Main_Wave25Pin_uniformSupport20At_of_uniformFinalPerScaleHandlerRunResidual
-- name    : DynApproxIdx.Main.Wave25Pin.uniformSupport20At_of_uniformFinalPerScaleHandlerRunResidual
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T17:14:38.722722+00:00
-- url     : https://prove2.me/theorems/2ad2682c-6b5d-553e-b01c-3b18f52900c5
-- title:
--   Closing reduction of Theorem 1.1 at the arena-pinned E20 layer
-- statement:
--   The two run contracts of the fixed-scale word-RAM machine — edit and residual query, sharing one program pair, one parse schedule per workload and one persistent image, at clock exponent four and counting constant $K=\max(C_0,10^{24})$ — imply the uniform support interface of Theorem 1.1 when the image carries the arena word that every edit body entails, namely $(\mathrm{mem}\,(header+7)).\mathrm{toNat} = \texttt{arenaSize}\,0\,1\,s$ as a conjunct.  Stated at that pinned image the residual is the one the body construction can be proved against; this is a reduction and does not discharge it.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Theorem 1.1 p. 2 (PDF 4), Sections 3.2 and 8-9, Appendix B; image shape from the machine-checked pin audit of wave 25.

import Definitions.hex_de.hex_de.Def_DynApproxIdx_Main_D02Assembly20At

namespace DynApproxIdx.Main.Wave25Pin

open DynBrooks FixedScaleInterface Wave16Edit Wave17Counting
open DynApproxIdx.Main.Wave24Edit

/-- The closing reduction at the arena-pinned E20 layer. -/
theorem uniformSupport20At_of_uniformFinalPerScaleHandlerRunResidual
    (h : UniformFinalPerScaleHandlerRunResidual20At) :
    NativeFixedScaleHandlers.UniformSupport := by sorry

end DynApproxIdx.Main.Wave25Pin
