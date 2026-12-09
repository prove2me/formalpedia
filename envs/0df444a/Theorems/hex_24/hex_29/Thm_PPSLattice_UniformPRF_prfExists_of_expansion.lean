-- Prove2me | Theorems.hex_24.hex_29.Thm_PPSLattice_UniformPRF_prfExists_of_expansion
-- name    : PPSLattice.UniformPRF.prfExists_of_expansion
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:59:06.286236+00:00
-- url     : https://prove2.me/theorems/24298409-acf6-5cd9-9c11-0b3dbae0405c
-- title:
--   Adaptive variable-input GGM pseudorandom functions from a uniform two-child expansion
-- statement:
--   An efficient pseudorandom two-child expansion yields a uniform PRF on arbitrary finite bit-string queries. Its published tuple evaluator is polynomial time, and every uniform polynomial-time reactive adversary has negligible advantage over a lazy uniform random function with the same output width.
-- source:
--   GGM from the fixed-width expansion used by the lattice-based broadcast encryption mission's blind-garbling primitive.

import Definitions.hex_39.hex_2e.Def_PPSLattice_UniformPRF
import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false
open QAlgorithms.Complexity PPSLattice PPSLattice.UniformPRF PPSLattice.GarbRows
open PPSLattice.TwoKeyTree OAI.MetricKMedian.Binary.Automatic

theorem PPSLattice.UniformPRF.prfExists_of_expansion (g : ExpansionFamily)
    (hTime : PolyTimeComputable (expansionWord g))
    (hSecure : ExpansionPseudorandom g) :
    ∃ F : PRFFamily, Poly (fun w : Str => List.ofFn
      (F (BeyondDS.decNat ((BeyondDS.untup w).getD 0 []))
        (readLabel (BeyondDS.decNat ((BeyondDS.untup w).getD 0 []))
          ((BeyondDS.untup w).getD 1 []))
        ((BeyondDS.untup w).getD 2 []))) ∧ Secure F := by sorry
