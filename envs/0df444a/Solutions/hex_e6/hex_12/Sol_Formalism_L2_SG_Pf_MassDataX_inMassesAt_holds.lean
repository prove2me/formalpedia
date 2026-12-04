-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.inMassesAt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:34:48.164786+00:00
-- url     : https://prove2.me/submissions/54943378-b462-4a96-a222-5dd7199c38ed

import Definitions.hex_b8.hex_f6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataMasses
import Definitions.hex_d1.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLeaves
import Definitions.hex_21.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXSA
import Definitions.hex_d0.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXMasses
import Theorems.hex_1a.hex_e2.Thm_Formalism_L2_SG_Pf_MassDataX_classFinite_holds
import Theorems.hex_60.hex_6d.Thm_Formalism_L2_SG_Pf_MassDataX_hinfCompact_holds
import Theorems.hex_ef.hex_33.Thm_Formalism_L2_SG_Pf_MassDataX_kCompactOpen_holds
import Theorems.hex_6e.hex_af.Thm_Formalism_L2_SG_Pf_MassDataX_strongApproxN_holds
import Theorems.hex_72.hex_6a.Thm_MassDataMassesW_kCompactOpen_holds
import Theorems.hex_89.hex_50.Thm_P2M_massDataMasses_of__3fc10c54eef1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
open Formalism.L2.SG.TypedSets
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
      (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : LocIn (TypX X)) (A : AnIn),
      InMassesAt X hb hK FdN FdN' u u' X0 L A :=
  massDataMasses_of' hinfCompact_holds kCompactOpen_holds classFinite_holds strongApproxN_holds
end Formalism.L2.SG.Pf.MassDataX
