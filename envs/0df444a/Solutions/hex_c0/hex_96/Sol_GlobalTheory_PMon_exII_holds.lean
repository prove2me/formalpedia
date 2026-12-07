-- Prove2me | solution 1 for GlobalTheory.PMon.exII_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:51.311849+00:00
-- url     : https://prove2.me/submissions/95a1407c-d973-4f27-a08f-88433ccab68b

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroFrobVectorResidueZeroStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroFrobVectorResidueZeroProof
import Theorems.hex_6f.hex_e2.Thm_GlobalTheory_T_exists_nonzero_frobVector_residue_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon
namespace GlobalTheory.PMon
theorem _root_.solution : ExII := GlobalTheory.T.exists_nonzero_frobVector_residue_zero
end GlobalTheory.PMon
