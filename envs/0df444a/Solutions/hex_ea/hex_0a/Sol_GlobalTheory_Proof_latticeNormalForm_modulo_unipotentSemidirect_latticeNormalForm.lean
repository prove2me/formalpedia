-- Prove2me | solution 1 for GlobalTheory.Proof.latticeNormalForm_modulo_unipotentSemidirect.latticeNormalForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:39:07.112985+00:00
-- url     : https://prove2.me/submissions/2680a70e-08f8-4a64-9e4e-277094790938

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
import Definitions.hex_b5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormModuloUnipotentSemidirect
import Theorems.hex_1c.hex_a0.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_latticeNormalForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.latticeNormalForm_modulo_unipotentSemidirect
namespace GlobalTheory.Proof.latticeNormalForm_modulo_unipotentSemidirect
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect.LatticeNormalForm :=
  GlobalTheory.Proof.LatticeNormalFormUnipotent.latticeNormalForm
end GlobalTheory.Proof.latticeNormalForm_modulo_unipotentSemidirect
