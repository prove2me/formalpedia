-- Prove2me | solution 1 for Formalism.MainNotions.N.rank_invariant_of_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:40:32.561137+00:00
-- url     : https://prove2.me/submissions/4c663934-5f14-4c3b-8728-d5f0e192a965

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_4d.hex_04.Thm_Formalism_MainNotions_N_theta_scalar_family_of_eigenvalue
import Theorems.hex_6f.hex_3e.Thm_Formalism_MainNotions_N_rank_invariant_family_of_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : EigenvalueAdmittedFamily Fm) (hI : IsotF Fm) (hR : MjRankF Fm) :
    SmallLevelRankEq Fm := rank_invariant_family_of_scalar Fm (theta_scalar_family_of_eigenvalue Fm h) hI hR
end Formalism.MainNotions.N
