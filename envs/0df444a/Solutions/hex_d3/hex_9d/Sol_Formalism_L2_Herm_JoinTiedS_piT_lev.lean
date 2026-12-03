-- Prove2me | solution 1 for Formalism.L2.Herm.JoinTiedS.piT_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:07:39.012051+00:00
-- url     : https://prove2.me/submissions/8ca5def0-38a9-4b65-a2b8-b928baf7dc13

import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
import Theorems.hex_aa.hex_ef.Thm_Formalism_L2_Herm_piTLevelS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Herm
namespace JoinTiedS
theorem _root_.solution {D : D7} {X : FullTiedS D} {lev : LevelData D} {eX : ErrX D} {Gt : GatTies D}
    (J : JoinTiedS X lev eX Gt) : PiTLevel D lev eX := by
  obtain ⟨rfl, rfl, _⟩ := J
  exact piTLevelS X
end JoinTiedS
end Formalism.L2.Herm
