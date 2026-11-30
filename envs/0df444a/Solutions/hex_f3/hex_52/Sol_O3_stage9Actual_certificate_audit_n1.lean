-- Prove2me | solution 1 for O3.stage9Actual_certificate_audit_n1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:32.965741+00:00
-- url     : https://prove2.me/submissions/5cfbf499-a579-4456-9fb7-aa8b661da2c7

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Theorems.hex_bf.hex_c9.Thm_O3_stage9Actual_certificate_identity

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) (fstar : ℝ) (hM : M ≠ 0) :
    let cfg := stage9ExecutionConfig 1 oracle M U
    ogmgFunctionValue cfg 0 - fstar -
        (stage9Theta 1 0) ^ 2 / (2 * M) * ogmgGradientSq cfg 1 =
      Stage9Certificate.ogmgCertificateRhs 1 (stage9Kappa 1)
        (stage9ActualPsi cfg fstar) (ogmgPairTerm cfg) :=
  stage9Actual_certificate_identity 1 (by omega) oracle M U fstar hM
end O3
