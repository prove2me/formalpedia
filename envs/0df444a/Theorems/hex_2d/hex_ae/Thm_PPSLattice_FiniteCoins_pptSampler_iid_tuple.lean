-- Prove2me | Theorems.hex_2d.hex_ae.Thm_PPSLattice_FiniteCoins_pptSampler_iid_tuple
-- name    : PPSLattice.FiniteCoins.pptSampler_iid_tuple
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:44:47.453677+00:00
-- url     : https://prove2.me/theorems/2daed37b-7678-510b-9374-9b6861f1e65f
-- title:
--   A single polynomial fair-bit tape for independent PPT sampler repetitions
-- statement:
--   An arbitrary exact PPT sampler can be run an input-specified number of times independently, with the number given in unary. A single polynomial clock bounds the shared fair-bit tape, and the ordered sample words are returned as a self-delimiting tuple.
-- source:
--   Finite-coin realization of Construction 4.6 in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem pptSampler_iid_tuple {ι : Type} (code : ι → Str) (law : ι → PMF Str)
    (h : PPTSampler code law) :
    PPTSampler (fun a : ι × ℕ => BeyondDS.tup [code a.1, encNat a.2])
      (fun a => (iidVec (law a.1) a.2).map (fun samples => BeyondDS.tup (List.ofFn samples))) := by sorry

end PPSLattice.FiniteCoins
