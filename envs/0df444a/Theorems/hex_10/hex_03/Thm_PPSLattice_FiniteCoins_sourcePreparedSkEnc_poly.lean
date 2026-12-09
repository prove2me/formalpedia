-- Prove2me | Theorems.hex_10.hex_03.Thm_PPSLattice_FiniteCoins_sourcePreparedSkEnc_poly
-- name    : PPSLattice.FiniteCoins.sourcePreparedSkEnc_poly
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:47:56.149953+00:00
-- url     : https://prove2.me/theorems/1003e142-0924-561d-a0b2-cd8f819d5200
-- title:
--   Polynomial-time parameter preparation for the finite PPS construction
-- statement:
--   A total polynomial-time machine prepares exactly the numerical parameter words used by the finite-coin construction, including all unary dimensions, Gaussian cutoffs and ticket lengths and the binary padding range.
-- source:
--   Construction 4.6, Fig. 1 and Remark 4.9 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_88.hex_6f.Def_PPSLattice_Construction46FiniteGSetup
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem sourcePreparedSkEnc_poly (P : Params) (c : ℕ) (hP : P.Valid c) :
    PolyTimeOn skEncInputCode (fun a => (sourcePreparedSkEnc P a).code) := by sorry

end PPSLattice.FiniteCoins
