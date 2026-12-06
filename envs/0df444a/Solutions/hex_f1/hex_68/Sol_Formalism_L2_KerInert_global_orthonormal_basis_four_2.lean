-- Prove2me | solution 2 for Formalism.L2.KerInert.global_orthonormal_basis_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:35:09.444748+00:00
-- url     : https://prove2.me/submissions/6f54b483-a779-4abd-b123-b17190118b75

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_93.hex_f8.Thm_Formalism_L2_KerInert_MMOnb_globONB_of
import Theorems.hex_4f.hex_e3.Thm_Formalism_L2_KerInert_one_theta_orthonormal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert
namespace Formalism.L2.KerInert
theorem _root_.solution : GlobONB := MMOnb.globONB_of one_theta_orthonormal
end Formalism.L2.KerInert
