-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.mfin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:15:12.211617+00:00
-- url     : https://prove2.me/submissions/a19eb7c8-7c37-4d42-bc43-7b8bce6334c5

import Definitions.hex_66.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieLatFin
import Definitions.hex_50.hex_9a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CompFintype
import Definitions.hex_8b.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_HtupWLeHtupJ
import Theorems.hex_8f.hex_f9.Thm_Formalism_MainNotions_G_CmpJ_htupW_le_htupJ
import Theorems.hex_eb.hex_a1.Thm_Formalism_L2_G_Cmp_mem_funMod_iff
import Theorems.hex_e5.hex_de.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_m_finite
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp
variable {D : D7}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (Gt : GatTies D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w hg)} (Lv : Levels Fl) (j : ℕ)
    (h : (gatJ Lv j).FinClasses) : Module.Finite (D.gat u w hg).O (gatJ Lv j).M := by
  refine Formalism.MainNotions.FormalGroupSystem.Pf.m_finite (gatJ Lv j) h ?_
  intro F hF
  have h1 := (mem_funMod_iff (gatJ Lv j) (gatJ Lv j).P.HtupW F).1 hF
  refine (mem_funMod_iff (gatJ Lv j) (gatJ Lv j).P.Htup F).2 fun i => ?_
  exact ⟨fun L hL => htupW_le_htupJ Gt u w hg Fl j L ((h1 i).1 L hL), (h1 i).2⟩
end Formalism.MainNotions.G.CmpJ
