-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.Incl.zt2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:50:39.722485+00:00
-- url     : https://prove2.me/submissions/bb06d4a1-75c1-4f36-83be-3ea6ac59132f

import Definitions.hex_9b.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafDefs
import Definitions.hex_89.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Zt2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
set_option maxHeartbeats 200000
namespace Formalism.BasicNotions.CmpTie.Incl
theorem _root_.solution (z : Reformulated.AutPerF.AinfInv l (NC l)) :
    toBDeRhamPlus (↥(normInteger ℂ_[l])) l z = algebraMap (Reformulated.AutPerF.AinfInv l (NC l)) (Reformulated.AutPerF.BdRPlus l (NC l)) z := rfl
end Formalism.BasicNotions.CmpTie.Incl
