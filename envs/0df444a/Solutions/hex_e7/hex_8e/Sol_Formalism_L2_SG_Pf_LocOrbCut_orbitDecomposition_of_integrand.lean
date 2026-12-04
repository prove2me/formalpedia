-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.orbitDecomposition_of_integrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:18:51.430297+00:00
-- url     : https://prove2.me/submissions/624acc89-119d-4c52-ad6d-8a605ffe820d

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_SG_Pf_LocOrbCut_orbitDecomposition_of_three
import Theorems.hex_20.hex_55.Thm_Formalism_L2_SG_Pf_LocOrbCut_wt
import Theorems.hex_cf.hex_35.Thm_Formalism_L2_SG_Pf_LocOrbCut_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable [IsTopologicalRing E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution (M : Loc.Model F E) (hOK : M.OK) {m : ℕ} (a : Loc.Pt E (m + 1)) (c : M.Cls m)
    (hV : IntegrandConstantOnOrbit M a c) : OrbCut M a c :=
  orbitDecomposition_of_three M hOK a c (wt M hOK a) (rep M hOK a) hV
end Formalism.L2.SG.Pf.LocOrbCut
