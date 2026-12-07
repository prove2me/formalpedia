-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.genXiRev_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:48:11.863854+00:00
-- url     : https://prove2.me/submissions/30592f34-0c7c-4924-88a3-2b8e2bacc2c9

import Mathlib
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Definitions.hex_25.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowLatOfMove
import Definitions.hex_04.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInB
import Definitions.hex_9f.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AdmissibleLocalPartner
import Theorems.hex_5c.hex_43.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Cm_props
import Theorems.hex_c4.hex_b4.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_admissible_local_term
import Theorems.hex_0b.hex_8f.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locTerm_f__eq_6e62427f46ae
import Theorems.hex_49.hex_07.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Cm_inv_props
import Theorems.hex_df.hex_90.Thm_Formalism_L2_SG_Pf_GeneratorChange_gen_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.BBTie Formalism.L2.SG.Pf.GeneratorChange
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution : GenXiRev Zd u' F0 := by
  intro Λ F' p hR hA1 _ hgen
  set ξ := admXi D Λ (lf D F0) F' with hξdef
  have hu := admissibility_witness_unitriangular Λ (lf D F0) F'
  obtain ⟨hii, hii', hi0, hi1⟩ := Cm_inv_props Zd p ξ hu.1 hu.2
  obtain ⟨hC0, hC1, hCO⟩ := Cm_props Zd p ξ⁻¹ hi0 hi1
  obtain ⟨-, -, hCiO⟩ := Cm_props Zd p ξ hu.1 hu.2
  set t₁ : Loc.Term (Vp D p) (Zd.M p) D.R.rS := ⟨lattice₂ D Zd.M p Λ, (locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u')).f,
    locF' Zd p F', (locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u')).T,
    (locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u')).T'⟩ with ht₁
  have e : locTerm Zd p Λ (lf D F0) F' (Tu D u) (Tu D u') = chg t₁ (comb (Cm Zd p ξ⁻¹) t₁.f') := by
    show _ = (⟨_, _, comb (Cm Zd p ξ⁻¹) (locF' Zd p F'), _, _⟩ : Loc.Term (Vp D p) (Zd.M p) D.R.rS)
    rw [← locTerm_f'_eq]
    rfl
  rw [e]
  refine gen_change (locH Zd p) t₁ (Cm Zd p ξ⁻¹) (Cm Zd p ξ) hC0 hC1 hCO hCiO hii hii' (fun g hg => ?_) hgen
  rw [← e]
  exact admissible_local_term Zd p F0 Λ F' hR ⟨1, hA1⟩ g hg
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
