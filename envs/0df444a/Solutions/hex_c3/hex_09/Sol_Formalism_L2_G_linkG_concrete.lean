-- Prove2me | solution 1 for Formalism.L2.G.linkG_concrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:11:05.212497+00:00
-- url     : https://prove2.me/submissions/0846c6f8-4526-4272-9269-9de806c67035

import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_9b.hex_6f.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleFamilyNoKernel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_4f.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_LinkGConcreteNoKer
import Theorems.hex_bd.hex_6e.Thm_Formalism_L2_G_stdSubF_of_tied
import Theorems.hex_33.hex_ed.Thm_Formalism_L2_G_gatEF_of_tied
import Theorems.hex_53.hex_f2.Thm_Formalism_L2_G_npDescF_of_tied
import Theorems.hex_8b.hex_ae.Thm_Formalism_L2_G_link_of_numbers_proved
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_3a.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_TransportedAlt_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G
theorem _root_.solution (𝒞 : FamClass) (h : Loc)
    (hT : Closed 𝒞 fun Fm _ => GroupCompatibilityFamily Fm)
    (hsys : Closed 𝒞 fun Fm _ => Ev Fm fun x i => LocalDataSystem (Fm.Gx x i) (Fm.Gy x i) (Formalism.MainNotions.AuxBlock8.lowU (Fm.D x i)))
    (hsysS : Closed 𝒞 fun Fm _ => Ev Fm fun x i => LocalDataSystem (Fm.Gx x i) (Fm.Gy x i) (Formalism.MainNotions.G.lowFE (Fm.L x i)))
    (h2 : Closed 𝒞 fun Fm _ => Adm2F Fm) :
    Closed 𝒞 fun Fm _ => LinkG Fm := by
  refine link_of_numbers_proved 𝒞 h ?_ h2 (hT.imp fun Fm _ _ ht => npDescF_of_tied Fm ht)
  exact ((hT.and hsys).and hsysS).imp fun Fm _ _ hh =>
    { gatE := gatEF_of_tied Fm hh.1.1
      stdSub := stdSubF_of_tied Fm hh.1.1
      localSystemLowTerm := hh.1.2
      localSystemSizeLowTerm := hh.2 }
end Formalism.L2.G
