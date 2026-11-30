-- Prove2me | solution 1 for Formalism.L2.KerInert.lamCIota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:25.230975+00:00
-- url     : https://prove2.me/submissions/3143003c-032b-42c2-a07d-46cedf4030de

import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_df.hex_16.Def_ReciprocityTheory_ReductiveGroups_LatticeEmbeddings_IotaPlaceB
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Theorems.hex_72.hex_31.Thm_Formalism_L2_KerInert_lattice_embedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions
namespace Formalism.L2.KerInert
theorem _root_.solution : LamCIota := lattice_embedding
end Formalism.L2.KerInert
