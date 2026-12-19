-- Prove2me | solution 1 for UpperTheory.V.Lit.oneUse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:53:12.958489+00:00
-- url     : https://prove2.me/submissions/5a7e9efb-bedd-4b09-a027-979ab1976fc2

import Definitions.hex_0b.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HasQOfSmallSubOne
import Definitions.hex_af.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_OneUseOf
import Definitions.hex_02.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsHilbertModularFormCongrOne
import Theorems.hex_fb.hex_71.Thm_UpperTheory_V_Published_exists_hilbertModularForm_congr_one
import Theorems.hex_f1.hex_ea.Thm_UpperTheory_V_Lit_oneUse_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V
namespace UpperTheory.V
namespace Lit
theorem _root_.solution : Lit.OneUse := Lit.oneUse_of Published.exists_hilbertModularForm_congr_one
end Lit
end UpperTheory.V
